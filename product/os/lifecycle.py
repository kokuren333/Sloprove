"""One volatile extension slot. Ticks count published results."""

import re

TRANSITIONS = {
    "empty": {"add": "staged"},
    "staged": {"enable": "active", "revert": "empty"},
    "active": {"disable": "staged", "revert": "empty"},
}


def parse_controls(controls, total):
    if len(controls) > 79 or controls.count(",") >= 8:
        raise ValueError("invalid_controls")
    actions = []
    state = "empty"
    for token in ([] if controls == "-" else controls.split(",")):
        m = re.fullmatch(r"(0|[1-9][0-9]{0,2})(add|enable|disable|revert)", token)
        if not m:
            raise ValueError("invalid_controls")
        at, action = int(m[1]), m[2]
        if (at > total or (actions and at < actions[-1][0])
                or action not in TRANSITIONS[state]):
            raise ValueError("invalid_controls")
        state = TRANSITIONS[state][action]
        actions.append((at, action))
    if state != "empty":
        raise ValueError("invalid_controls")
    return tuple(actions)
