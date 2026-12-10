"""Carry a parked branch across a file move. Not built in this stage.

TODO: replay the committed move and rename maps onto a branch (git mv, then rewrite imports and
namespaces). There are no such maps yet, because nothing has moved.
"""


def run(args):
    print("port: not built yet. No file has moved, so there is nothing to carry a branch across.")
    return 2
