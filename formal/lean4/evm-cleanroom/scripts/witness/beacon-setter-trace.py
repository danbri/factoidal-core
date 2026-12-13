"""Bounded test-only EIP-4788 setter trace; not a general EVM."""
T = 1710338236
SYSTEM = (1 << 160) - 2
CODE = bytes.fromhex('3373fffffffffffffffffffffffffffffffffffffffe14604d57602036146024575f5ffd5b5f35801560495762001fff810690815414603c575f5ffd5b62001fff01545f5260205ff35b5f5ffd5b62001fff42064281555f359062001fff015500')


def setter(timestamp, root, initial):
    slots = dict(initial)
    stack = []
    pc = 0
    writes = []
    for steps in range(64):
        op = CODE[pc]
        pc += 1
        if 0x5f <= op <= 0x7f:
            n = op - 0x5f
            stack.append(int.from_bytes(CODE[pc:pc+n], 'big'))
            pc += n
        elif op == 0x33:
            stack.append(SYSTEM)
        elif op == 0x14:
            stack.append(int(stack.pop() == stack.pop()))
        elif op == 0x57:
            dest, cond = stack.pop(), stack.pop()
            if cond:
                assert CODE[dest] == 0x5b
                pc = dest
        elif op == 0x5b:
            pass
        elif op == 0x42:
            stack.append(timestamp)
        elif op == 0x06:
            a, b = stack.pop(), stack.pop()
            stack.append(a % b if b else 0)
        elif op == 0x81:
            stack.append(stack[-2])
        elif op == 0x55:
            key, value = stack.pop(), stack.pop()
            writes.append((key, value))
            if value:
                slots[key] = value
            else:
                slots.pop(key, None)
        elif op == 0x35:
            offset = stack.pop()
            stack.append(int.from_bytes(root[offset:offset+32].ljust(32, b'\0'), 'big'))
        elif op == 0x90:
            stack[-1], stack[-2] = stack[-2], stack[-1]
        elif op == 0x01:
            stack.append((stack.pop() + stack.pop()) % (1 << 256))
        elif op == 0x00:
            assert not stack
            return slots, writes, steps + 1
        else:
            raise AssertionError(hex(op))
    raise AssertionError('step bound')


for t in (T, T + 8191, 8191, 8192):
    i = t % 8191
    old = {i: max(t-8191, 1), i+8191: 99, 20000: 42}
    for byte in (0x19, 0x20, 0):
        root = bytes([byte])*32
        v = int.from_bytes(root, 'big')
        slots, writes, steps = setter(t, root, old)
        assert writes == [(i, t), (i+8191, v)]
        assert slots[i] == t and slots[20000] == 42
        assert (i+8191 in slots) == bool(v)
        assert slots.get(i+8191, 0) == v
        print(t, hex(byte), steps, 'deleted' if not v else 'replaced')
print('12 setter traces passed')
