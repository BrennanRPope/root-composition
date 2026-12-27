"""What two versions of a generated list differ by, for testing the tools that write one. Not a test itself. docs/TESTS.md."""


def changed_lines(before, after):
    """The lines gone from the first text, and the lines new in the second."""
    old, new = before.splitlines(), after.splitlines()
    return [line for line in old if line not in new], [line for line in new if line not in old]
