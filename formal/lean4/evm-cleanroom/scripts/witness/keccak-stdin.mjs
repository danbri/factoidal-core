// Test-only fallback for CI systems whose OpenSSL lacks Keccak-256.
import {readFileSync} from 'node:fs';
import {keccak} from './oracle.mjs';
process.stdout.write(Buffer.from(keccak(readFileSync(0))));
