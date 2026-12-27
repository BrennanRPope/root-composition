"""Builds index.html from template.html, with counts from checks_output.txt."""
import re
out = open('checks_output.txt').read()
n = re.search(r'(\d+) of (\d+) checks pass', out)
html = open('template.html').read().replace('__CHECKS__', n.group(1), 1).replace('__CHECKS__', n.group(2), 1)
open('index.html', 'w').write(html); print('built', n.group(0), len(html.splitlines()), 'lines')
