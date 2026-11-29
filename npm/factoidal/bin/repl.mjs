// Terminal input and standard SPARQL Protocol transport for the factoidal CLI.

export class ReadCommandError extends Error {}

export function endpointUrl (text) {
  let url
  try {
    url = new URL(text)
  } catch {
    throw new ReadCommandError('expected an HTTP(S) SPARQL endpoint URL')
  }
  if (!['http:', 'https:'].includes(url.protocol) || url.username || url.password || url.hash) {
    throw new ReadCommandError('expected an HTTP(S) SPARQL endpoint URL without user information or a fragment')
  }
  if (url.searchParams.has('update')) throw new ReadCommandError('an endpoint URL cannot carry a SPARQL update')
  return url
}

export async function readEndpoint (endpoint, sparql, form) {
  const url = new URL(endpoint)
  url.searchParams.set('query', sparql)
  const graph = form === 'construct' || form === 'describe'
  const mediaType = graph ? 'application/n-triples' : 'application/sparql-results+json'
  let response
  try {
    response = await fetch(url, {
      headers: { accept: mediaType },
      redirect: 'error',
      signal: AbortSignal.timeout(30_000)
    })
  } catch {
    throw new ReadCommandError('SPARQL endpoint request failed')
  }
  if (!response.ok) {
    await response.body?.cancel()
    throw new ReadCommandError(`SPARQL endpoint returned HTTP ${response.status}`)
  }
  const actualType = response.headers.get('content-type')?.split(';', 1)[0].trim().toLowerCase()
  if (actualType !== mediaType) {
    await response.body?.cancel()
    throw new ReadCommandError(`SPARQL endpoint did not return ${mediaType}`)
  }
  try {
    return graph ? await response.text() : await response.json()
  } catch {
    throw new ReadCommandError(`could not read the endpoint's ${mediaType} response`)
  }
}

/**
 * Read whole SPARQL lines. A line containing only .run is the delimiter,
 * so quotes, comments and semicolons reach the engine unchanged.
 */
export async function runRepl (session) {
  const { createInterface } = await import('node:readline')
  const { stdin, stderr } = await import('node:process')
  const terminal = Boolean(stdin.isTTY && stderr.isTTY)
  const input = createInterface({ input: stdin, output: stderr, terminal, historySize: 0 })
  let lines = []
  let status = 0
  const prompt = () => {
    if (terminal) input.prompt()
  }

  try {
    if (terminal) {
      stderr.write('Factoidal REPL. Enter .help for commands.\n')
      input.setPrompt('factoidal> ')
    }
    prompt()
    for await (const line of input) {
      const text = line.trim()
      if (text === '.quit') return status
      if (text === '.clear') {
        lines = []
      } else if (text === '.run') {
        status = await session.query(lines.join('\n'))
        lines = []
      } else if (lines.length === 0 && text.startsWith('.')) {
        const [name] = text.split(/\s+/, 1)
        const result = await session.command(name, text.slice(name.length).trim())
        if (result !== undefined) status = result
      } else if (lines.length > 0 || text.length > 0) {
        lines.push(line)
      }
      input.setPrompt(lines.length === 0 ? 'factoidal> ' : '       ... ')
      prompt()
    }
    if (lines.length > 0) return await session.query(lines.join('\n'))
    return status
  } finally {
    input.close()
  }
}
