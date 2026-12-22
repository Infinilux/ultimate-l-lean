import UltimateL_Intro_CantorSpace

/-!
# Fusion of cylinders through all internally indexed dense open sets

This argument uses ZFC's dependent choice *inside* the structure.
An external sequence of standard finite approximations would not work in
a nonstandard model and would not even give an internal real in general.
-/

namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} {w X T n C D U F : M.Domain}

set_predicate Step / step_m (w X T n F i C D) in M :=
  ⟪D ⊆ C ∧ ∀ U ∈ T, rd_entry0_sat_l(i,U,F) →
    D ⊆ U ∧ ∀ x ∈ D, ∀ y ∈ X, Flip(w,n,x,y) → y ∈ U⟫

/-- Every internally indexed nested chain of cylinders has nonempty
intersection. A coordinate not forced to 1 at any stage is set to 0. -/
theorem nested (Z : M.Models ZF) (space : CantorSpace M w X T)
    {P G} (pool : ∀ B, M.mem B P → Basic (M := M) w X B)
    (seq : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G w P)
    (adj : ∀ i j A B, M.SuccessorOf j i →
      Rd_entry_d i A G → Rd_entry_d j B G → M.MemberSubset B A) :
    ∃ x, M.mem x X ∧ ∀ i B, Rd_entry_d i B G → M.mem x B := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let φ : BinarySchema 0 := ⟨closedₛ Formula.subset .newest (.bound 1)⟩
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => G⟩
  have read x y : φ.denote ρ x y ↔ M.MemberSubset y x := by
    simp only [schema_eval, φ, Formula.satisfies_subset_iff]
    rfl
  have mono := ZF.rel_chain_l I Z φ ρ space.1 seq
    (fun A B C _ _ _ ab bc => (read A C).mpr fun t ht =>
      (read A B).mp ab t ((read B C).mp bc t ht))
    (fun i j A B ij ia jb => (read A B).mpr (adj i j A B ij ia jb))
  have common {i j A B} (ia : Rd_entry_d i A G) (jb : Rd_entry_d j B G) :
      ∃ x, M.mem x A ∧ M.mem x B := by
    have ha := pool _ (seq.output_mem_of_pairMember ia)
    have hb := pool _ (seq.output_mem_of_pairMember jb)
    have wo := space.1.isOrdinal (ZF.modelsKP Z)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z)
        (wo.mem (seq.input_mem_of_pairMember ia)) (wo.mem (seq.input_mem_of_pairMember jb))
      with rfl | ij | ji
    · obtain rfl := seq.1.2 _ _ _ ia jb
      obtain ⟨x, hx⟩ := ha.nonempty
      exact ⟨x, hx, hx⟩
    · obtain ⟨x, hx⟩ := hb.nonempty
      exact ⟨x, (read A B).mp (mono _ _ _ _ ij ia jb) x hx, hx⟩
    · obtain ⟨x, hx⟩ := ha.nonempty
      exact ⟨x, hx, (read B A).mp (mono _ _ _ _ ji jb ia) x hx⟩
  obtainₛ x, bits := ⟪k ∈ w | ∃ i B, rd_entry0_sat_l(i,B,G) ∧ ∀ a ∈ B, k ∈ a⟫
  have hx := (space.2.1 x).mpr fun k hk => ((bits k).mp hk).1
  refine ⟨x, hx, ?_⟩
  intro i B ib
  obtain ⟨n, hn, a, _, cyl⟩ := pool _ (seq.output_mem_of_pairMember ib)
  apply (cyl x).mpr
  refine ⟨hx, ?_⟩
  intro k hk
  constructor
  · intro ka
    exact (bits k).mpr ⟨bounded Z space hn k hk, i, B, ib,
      fun y hy => (((cyl y).mp hy).2 k hk).mp ka⟩
  · intro kx
    obtain ⟨_, j, D, jd, all⟩ := (bits k).mp kx
    obtain ⟨y, hy, hy'⟩ := common ib jd
    exact (((cyl y).mp hy).2 k hk).mpr (all _ hy')

/-- For a fixed tail flip, every cylinder contains a point x in every
D_i whose flip is also in every D_i. -/
theorem paired_residual (CM : M.Models ZFC) (space : CantorSpace M w X T)
    (n : M.Domain) (start : Basic (M := M) w X C)
    (dense : DenseSequence (M := M) w T F) :
    ∃ x y, M.mem x C ∧ M.mem y X ∧ Flip (M := M) w n x y ∧
      ResidualPoint (M := M) w T F x ∧ ResidualPoint (M := M) w T F y := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ P, pool := ⟪D ∈ 𝒫(X) | Basic(w,X,D)⟫
  let φ : UnarySchema 7 := ⟨closedₛ[step_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl]
    step_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [F,n,T,X,w].get i, fun _ => F⟩
  have read i A B : φ.denote ((ρ.push i).push A) B ↔ Step (M := M) w X T n F i A B := by
    simp only [schema_eval, φ, step_sat_l Z.1]
    rfl
  obtain ⟨G, seq, first, step⟩ := ZFC.indexed_choice_l I CM φ ρ space.1
    ((pool C).mpr ⟨start.sub, start⟩) (by
      intro i A hi ha
      obtain ⟨D, hd, id'⟩ := dense.1.2.1 i hi
      obtain ⟨B, hb, ba, bd, both⟩ := refine_twice Z space n
        ((pool A).mp ha).2 hd (dense.2 i hi D hd id')
      refine ⟨B, (pool B).mpr ⟨hb.sub, hb⟩, (read i A B).mpr ⟨ba, ?_⟩⟩
      intro E he ie
      obtain rfl := dense.1.2.2 i hi D hd E he id' ie
      exact ⟨bd, both⟩)
  have next (i j A B) (ij : M.SuccessorOf j i) (ia : Rd_entry_d i A G) (jb : Rd_entry_d j B G) :=
    (read i A B).mp (step i j A B ij ia jb)
  obtain ⟨x, _, all⟩ := nested Z space (fun B h => ((pool B).mp h).2)
    seq (fun i j A B ij ia jb => (next i j A B ij ia jb).1)
  obtain ⟨e, he, _⟩ := space.1.1.1
  obtain ⟨y, hy, eq⟩ := flip_exists Z space n x
  have both (i) (hi : M.mem i w) (D) (hd : M.mem D T) (id' : Rd_entry_d i D F) :
      M.mem x D ∧ M.mem y D := by
    obtain ⟨j, ij, hj⟩ := space.1.1.2 i hi
    obtain ⟨A, _, ia⟩ := seq.2.2 i hi
    obtain ⟨B, _, jb⟩ := seq.2.2 j hj
    obtain ⟨bd, image⟩ := (next i j A B ij ia jb).2 D hd id'
    exact ⟨bd x (all j B jb), image x (all j B jb) y hy eq⟩
  exact ⟨x, y, all _ _ (first e he), hy, eq, fun i h D hd u => (both i h D hd u).1,
    fun i h D hd u => (both i h D hd u).2⟩

/-- A set changing colour under every tail flip cannot agree with an
open set off a countable union of nowhere dense sets. -/
theorem same_open (CM : M.Models ZFC) (space : CantorSpace M w X T)
    (dense : DenseSequence (M := M) w T F) (hu : M.mem U T) :
    ∃ n, M.mem n w ∧ ∃ x y, M.mem x X ∧ M.mem y X ∧ Flip (M := M) w n x y ∧
      ResidualPoint (M := M) w T F x ∧ ResidualPoint (M := M) w T F y ∧
      (M.mem x U ↔ M.mem y U) := by
  let Z := ZFC.models_zf_l CM
  obtain ⟨sub, op⟩ := (space.2.2 U).mp hu
  have find : ∃ n, M.mem n w ∧ ∃ a, M.mem a X ∧
      ∀ x, M.mem x X → Agree (M := M) n a x → (M.mem a U ↔ M.mem x U) := by
    by_cases h : ∃ a, M.mem a U
    · obtain ⟨a, ha⟩ := h
      obtain ⟨n, hn, near⟩ := op a ha
      exact ⟨n, hn, a, sub a ha, fun x hx eq => iff_of_true ha (near x hx eq)⟩
    · obtain ⟨e, _, he⟩ := space.1.1.1
      exact ⟨e, he, w, (space.2.1 w).mpr (fun _ => id),
        fun x _ _ => iff_of_false (fun k => h ⟨_, k⟩) (fun k => h ⟨_, k⟩)⟩
  obtain ⟨n, hn, a, ha, color⟩ := find
  obtain ⟨C, hc⟩ := cylinder_exists Z X n a
  obtain ⟨x, y, h, hy, flip, rx, ry⟩ :=
    paired_residual CM space n (C := C) ⟨n, hn, a, ha, hc⟩ dense
  obtain ⟨hx, ax⟩ := (hc x).mp h
  have ay := ax.trans (flip.agree (bounded Z space hn))
  exact ⟨n, hn, x, y, hx, hy, flip, rx, ry, (color _ hx ax).symm.trans (color _ hy ay)⟩

end UltimateL.Intro.Category
