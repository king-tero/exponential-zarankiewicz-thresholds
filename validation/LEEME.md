# Verificación externa de R24.3

**Bernardo Quintero** · 19 de diciembre de 2026 · [Guía técnica en inglés](README.md)

Los tres verificadores externos han aceptado las demostraciones de los [501 teoremas seleccionados](targets.txt) y sus dependencias. La selección incluye los doce resultados numerados del artículo. Los [enunciados impresos](report/statements.txt) permiten contrastar las hipótesis y los cuantificadores con la página 18 del manuscrito. El [control de cobertura](report/coverage.log) comprueba que cada objetivo tiene cuerpo de prueba y que solo aparecen `propext`, `Classical.choice` y `Quot.sound`.

| Verificador | Prueba completa | Control correcto | Control alterado |
| --- | --- | --- | --- |
| [con-leche](report/con-leche.log) | Aceptada | Aceptado | [Rechazado](report/wrong-leche.log) |
| [con-ron](report/con-ron.log) | Aceptada | Aceptado | [Rechazado](report/wrong-ron.log) |
| [Nanoda](report/nanoda.log) | Aceptada | Aceptado | [Rechazado](report/wrong-nano.log) |

La alteración sustituye la demostración de `Thresholds.Paper.extension_size` por su tipo en un fichero de control separado. Con-ron también aceptó las mismas 501 raíces al [leer directamente los módulos compilados](report/olean.log).

## Comprobar el objeto de prueba sin instalar Mathlib

Descomprime el ZIP de validación en la carpeta del objeto comprimido. En Linux con Bash, Git, Elan, Python 3, zstd y las herramientas habituales de compilación, ejecuta desde esa carpeta el siguiente bloque. La primera ejecución descarga la versión fijada de con-leche y compila su verificador y su teorema de corrección con Lean 4.37.0.

~~~sh
(cd r24.3-validation && sha256sum -c SHA256SUMS)
mkdir -p received
sed -n '2p' r24.3-validation/release.sha256 | sha256sum -c -
zstd -dc Quintero-R24.3-proof-export.ndjson.zst > received/r24.3.ndjson
bash r24.3-validation/model.sh tools received --export-only
~~~

## Reproducir desde las fuentes

En otra carpeta, junto a los dos ZIP, con Rust estable y Cargo instalados, ejecuta el siguiente bloque. El artículo y el exportador usan Lean 4.34.1. Elan elige la versión al entrar en cada proyecto.

~~~sh
unzip -q Quintero-R24.3-validation.zip
(cd r24.3-validation && sha256sum -c SHA256SUMS)
head -1 r24.3-validation/release.sha256 | sha256sum -c -
unzip -q Quintero-R24.3.zip
(cd r24.3/lean && lake exe cache get)
bash r24.3-validation/build.sh r24.3 tools
bash r24.3-validation/check.sh r24.3 tools results
bash r24.3-validation/model.sh tools results
(cd results && sed -n '3p' ../r24.3-validation/release.sha256 | sha256sum -c -)
~~~

La reconstrucción limpia del ZIP con las dependencias de Mathlib en caché produjo una exportación idéntica de 705.561.540 bytes. El [registro](report/summary.log) conserva los recuentos que anuncia cada verificador. Para comparar la cobertura se emplean los nombres de los teoremas.

Con-ron es una implementación en Rust de con-leche. Sus comprobaciones están relacionadas. El [teorema de con-leche](report/model-proof.log) presupone un modelo de teoría de conjuntos y unas condiciones de ejecución. Sigue siendo necesaria la revisión humana de la correspondencia entre las definiciones y el problema, la exposición y la prioridad científica. La [guía técnica](README.md) enlaza las versiones exactas de los tres verificadores y del exportador.

Se utilizó AI en el trabajo matemático, la formalización y la preparación del material.
