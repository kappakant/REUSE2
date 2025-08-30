# Assumes that definitions never have whitespace within and always have between
# TODO: preprocess TLA file to turn e.g. INIT == X into INIT == \n X
from dataclasses import dataclass, field
import re
import argparse
import ast

indent = "  "


@dataclass
class Component:
    variables: set
    fileName: str
    output: str = field(default="")


# global boilerplate (e.g. CONSTANT)
def generateGBP(lines, files):
    for file in files:
        file.output = file.output + f"{lines}\n\n"


# local boilerplates
def generateMODULENAME(files):
    dashes = 22 * "-"
    for file in files:
        file.output = file.output + f"{dashes} {file.fileName} {dashes}\n\n"


def generateVARIABLES(files):
    for file in files:
        variables = ", ".join(file.variables)
        file.output = file.output + f"VARIABLES == {variables}\n\n"


def generateVARS(files):
    for file in files:
        variables = ", ".join(file.variables)
        file.output = file.output + f"vars == <<{variables}>>\n\n"


# transitions and definitions (block has ==)
def contains(string, variables):
    inLine = set()
    for var in variables:
        if var in string:
            inLine.add(var)
    return inLine


def generateTransition(transition, title, files):
    def generateUNCHANGED(used, file):
        unchanged = ", ".join(file.variables - used)
        if unchanged:
            return f"{indent}/\\ UNCHANGED({unchanged})\n"
        else:
            return ""

    for file in files:
        definition = ""
        usedVars = set()
        for line in transition.split("\n"):
            if "UNCHANGED" in line.upper():
                continue

            if presentVars := contains(line, file.variables):
                usedVars = usedVars | presentVars
                definition = definition + f"{line}\n"

        if usedVars:
            definition = definition + generateUNCHANGED(usedVars, file)
            file.output = file.output + f"{title}== \n" + definition + "\n"


def generateDefinition(defn, title, files):
    for file in files:
        definition = ""
        usedOnce = False
        for line in defn.split("\n"):
            if _ := contains(line, file.variables):
                usedOnce = True
                definition = definition + f"{line}\n"

        if usedOnce:
            file.output = file.output + f"{title}== \n" + definition + "\n"


def generateEnd(end, files):
    for file in files:
        file.output = file.output + f"{end}"


def parse_args():
    parser = argparse.ArgumentParser(description="Process TLA+ file and split pairs.")
    parser.add_argument("--file", type=str, required=True, help="Path to the TLA+ file")
    parser.add_argument("--split", type=str, required=True,
                        help='List of tuples as a string, e.g. \'[("msgs", "rmState"), ("tmState", "tmPrepared")]\'')
    return parser.parse_args()


def main():
    args = parse_args()
    file = args.file
    split = ast.literal_eval(args.split)
    print("File:", file)
    print("Split:", split)

    with open(file, "r") as f:
        rawText = f.read()
        codeBlocks = re.split(r'\n\s*\n', rawText.strip())

    components = []
    for component in split:
        variables = {v for v in component}
        name = "_".join(sorted(variables))  # for consistent naming
        components.append(Component(variables, name))

    for block in codeBlocks:
        # perhaps it's controversial use, but I think it's prettier than ifelif
        match block:
            # ignore comments
            case _ if block.startswith("\\*"):
                continue

            # global boiler plate
            case _ if block.upper().startswith("CONSTANT"):
                generateGBP(block, components)

            case _ if block.upper().startswith("EXTEND"):
                generateGBP(block, components)

            # local boiler plate
            case _ if block.upper().startswith("--------"):
                generateMODULENAME(components)

            case _ if block.upper().startswith("VARIABLE"):
                generateVARIABLES(components)

            case _ if block.upper().startswith("VARS == "):
                generateVARS(components)

            # end must "come first" as == used in def and transitions
            case _ if block.startswith("===="):
                generateEnd(block, components)

            case _ if "\'" in block:
                TransitionTitle = block.split("=")[0]
                generateTransition(block, TransitionTitle, components)

            case _ if "==" in block:
                DefinitionTitle = block.split("=")[0]
                generateDefinition(block, DefinitionTitle, components)

    for component in components:
        with open(component.fileName + ".tla", "w") as c:
            c.write(component.output + "\n")


if __name__ == "__main__":
    main()
