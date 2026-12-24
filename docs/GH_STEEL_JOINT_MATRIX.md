# Steel §7.8 with the real arguments left variable

The [Steel DMT proof, §§7.5–7.8](https://math.berkeley.edu/~steel/papers/dm.pdf#page=39) uses a uniform finite-read transformation of homogeneity systems. The repository already supplies the SCS-to-presentation step (`gh_martin_two_suslin`), a finite-read OD flip and quantifier transformation (`gh_flip_graph`, `gh_forall_map`, `gh_project_graph`), and the real-template recursion (`gh_template_tests`). They are reused, not re-proved.

`gh_joint_names` builds a surjective finite-tuple coding by fixed OD continuous coordinate names, without assuming any coded real is OD. `gh_family_matrix` produces one OD finite-read graph over the whole native family. Starting from an actual SCS witness, `gh_joint_matrix_of_scs` obtains an OD numbered pool below Θ containing a presentation of that witness, and builds the matrix transformation on the whole family. `gh_traced_joint_four_matrix` discharges the original trace model's generator, determinacy, dependent choice, and Wadge minima, preserving the ordered literal tuple `(z,x,f,g)`.

This supplies the uniform matrix input for Steel's joint attempt tree. It constructs neither the required SCS witness from an arbitrary witness nor the Woodin scale theorem. In particular the independent witness-reflection step must not be read as proved by this module.
