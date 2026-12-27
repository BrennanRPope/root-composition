"""Builds index.html from template.html + figures.json, with counts from checks_output.txt."""
import json, re
d = json.load(open('figures.json'))
data = {'coef': d['coef'], 'grid': [r[:81] for r in d['grid']]}
out = open('checks_output.txt').read()
n = re.search(r'(\d+) of (\d+) checks pass', out)
html = open('template.html').read().replace('__DATA__', json.dumps(data, separators=(',', ':'))).replace('__CHECKS__', n.group(1), 1).replace('__CHECKS__', n.group(2), 1)
open('index.html', 'w').write(html); print('built', n.group(0), len(html.splitlines()), 'lines')
