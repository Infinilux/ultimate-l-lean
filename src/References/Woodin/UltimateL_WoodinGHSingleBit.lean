import UltimateL_Intro_TailColor

/-! The native category contradiction required by Martin–Monk.
In contrast to `TailColor`, only *one* internal coordinate is changed.
All fusion stages are indexed by the ambient model's own natural
numbers, not Lean's Nat. -/
namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} {w X T C D U F : M.Domain}

set_predicate GhSingleFlip / ghSingleFlip_m (w n x y) in M :=
  ⟪∀ i ∈ w, i ∈ y ↔ ((Formula.satisfies_extensionalEq_iff_eq(i,n)) ↔ i ∉ x)⟫

theorem GhSingleFlip.symm {n x y : M.Domain} (h : GhSingleFlip (M := M) w n x y) :
    GhSingleFlip (M := M) w n y x := by
  intro i iw
  rw [h i iw]
  by_cases e : i = n <;> simp [e, Classical.not_not]

theorem GhSingleFlip.isometry {n x y a b m : M.Domain}
    (hx : GhSingleFlip (M := M) w n x a) (hy : GhSingleFlip (M := M) w n y b)
    (s : M.MemberSubset m w) (eq : Agree (M := M) m x y) :
    Agree (M := M) m a b := by
  intro i hi
  rw [hx i (s i hi),hy i (s i hi),eq i hi]

theorem gh_single_flip_exists (Z : M.Models ZF) (space : CantorSpace M w X T) (n x : M.Domain) :
    ∃ y, M.mem y X ∧ GhSingleFlip (M := M) w n x y := by
  obtainₛ y, hy := ⟪i ∈ w | (i = n) ↔ i ∉ x⟫
  exact ⟨y,(space.2.1 y).mpr (fun i hi => ((hy i).mp hi).1),
    fun i iw => (hy i).trans (and_iff_right iw)⟩

theorem gh_refine_single_flip (Z : M.Models ZF) (space : CantorSpace M w X T)
    (n : M.Domain) (h : Basic (M := M) w X C) (hd : M.mem D T) (d : Dense (M := M) T D) :
    ∃ B, Basic (M := M) w X B ∧ M.MemberSubset B C ∧ M.MemberSubset B D ∧
      ∀ x, M.mem x B → ∀ y, M.mem y X → GhSingleFlip (M := M) w n x y → M.mem y D := by
  obtain ⟨m,hm,a,_,good⟩ := refine_dense Z space h hd d
  obtain ⟨b,hb,ab⟩ := gh_single_flip_exists Z space n a
  obtain ⟨V,hv⟩ := cylinder_exists Z X m b
  have openV := basic_open space (C := V) ⟨m,hm,b,hb,hv⟩
  obtain ⟨y,hy,yd⟩ := d V openV b (hv.center hb)
  obtain ⟨_,by'⟩ := (hv y).mp hy
  obtain ⟨l,hl,near⟩ := ((space.2.2 D).mp hd).2 y yd
  obtain ⟨k,hk,mk,lk⟩ := longer Z space hm hl
  obtain ⟨x,hx,yx⟩ := gh_single_flip_exists Z space n y
  have ax := ab.symm.isometry yx (bounded Z space hm) by'
  obtain ⟨B,hB⟩ := cylinder_exists Z X k x
  have sub z (hz : M.mem z B) :=
    good z ((hB z).mp hz).1 (ax.trans (((hB z).mp hz).2.mono mk))
  exact ⟨B,⟨k,hk,x,hx,hB⟩,fun z hz => (sub z hz).1,fun z hz => (sub z hz).2,
    fun z hz t ht flip => near t ht (yx.symm.isometry flip (bounded Z space hl) (((hB z).mp hz).2.mono lk))⟩

set_predicate GhSingleStep / ghSingleStep_m (w X T n F i C D) in M :=
  ⟪D ⊆ C ∧ ∀ U ∈ T, rd_entry0_sat_l(i,U,F) →
    D ⊆ U ∧ ∀ x ∈ D, ∀ y ∈ X, GhSingleFlip(w,n,x,y) → y ∈ U⟫

/-- One cylinder contains a point and its single chosen bit flip,
both meeting the whole internally given dense open sequence. Only the
first point is initially required to belong to the cylinder. -/
theorem gh_single_flip_residual (CM : M.Models ZFC) (space : CantorSpace M w X T)
    (n : M.Domain) (start : Basic (M := M) w X C) (dense : DenseSequence (M := M) w T F) :
    ∃ x y, M.mem x C ∧ M.mem y X ∧ GhSingleFlip (M := M) w n x y ∧
      ResidualPoint (M := M) w T F x ∧ ResidualPoint (M := M) w T F y := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ P,pool := ⟪D ∈ 𝒫(X) | Basic(w,X,D)⟫
  let φ : UnarySchema 7 := ⟨closedₛ[ghSingleStep_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl]
    ghSingleStep_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [F,n,T,X,w].get i, fun _ => F⟩
  have read i A B : φ.denote ((ρ.push i).push A) B ↔ GhSingleStep (M := M) w X T n F i A B := by
    simp only [schema_eval,φ,ghSingleStep_sat_l Z.1]
    rfl
  obtain ⟨G,seq,first,step⟩ := ZFC.indexed_choice_l I CM φ ρ space.1
    ((pool C).mpr ⟨start.sub,start⟩) (by
      intro i A hi ha
      obtain ⟨D,hd,iD⟩ := dense.1.2.1 i hi
      obtain ⟨B,hb,ba,bd,both⟩ := gh_refine_single_flip Z space n
        ((pool A).mp ha).2 hd (dense.2 i hi D hd iD)
      refine ⟨B,(pool B).mpr ⟨hb.sub,hb⟩,(read i A B).mpr ⟨ba,?_⟩⟩
      intro E he ie
      obtain rfl := dense.1.2.2 i hi D hd E he iD ie
      exact ⟨bd,both⟩)
  have next (i j A B) (ij : M.SuccessorOf j i) (ia : Rd_entry_d i A G) (jb : Rd_entry_d j B G) :=
    (read i A B).mp (step i j A B ij ia jb)
  obtain ⟨x,_,all⟩ := nested Z space (fun B h => ((pool B).mp h).2)
    seq (fun i j A B ij ia jb => (next i j A B ij ia jb).1)
  obtain ⟨e,he,_⟩ := space.1.1.1
  obtain ⟨y,hy,hflip⟩ := gh_single_flip_exists Z space n x
  have both i (hi : M.mem i w) D (hd : M.mem D T) (iD : Rd_entry_d i D F) :
      M.mem x D ∧ M.mem y D := by
    obtain ⟨j,ij,hj⟩ := space.1.1.2 i hi
    obtain ⟨A,_,ia⟩ := seq.2.2 i hi
    obtain ⟨B,_,jb⟩ := seq.2.2 j hj
    obtain ⟨bd,image⟩ := (next i j A B ij ia jb).2 D hd iD
    exact ⟨bd x (all j B jb),image x (all j B jb) y hy hflip⟩
  exact ⟨x,y,all _ _ (first e he),hy,hflip,fun i hi D hd u => (both i hi D hd u).1,
    fun i hi D hd u => (both i hi D hd u).2⟩

/-- The actual countably many dense open sets cannot distinguish every
single-bit flip on their common intersection by an open set. -/
theorem gh_same_open_single_flip (CM : M.Models ZFC) (space : CantorSpace M w X T)
    (dense : DenseSequence (M := M) w T F) (hu : M.mem U T) :
    ∃ n, M.mem n w ∧ ∃ x y, M.mem x X ∧ M.mem y X ∧ GhSingleFlip (M := M) w n x y ∧
      ResidualPoint (M := M) w T F x ∧ ResidualPoint (M := M) w T F y ∧ (M.mem x U ↔ M.mem y U) := by
  let Z := ZFC.models_zf_l CM
  obtain ⟨sub,op⟩ := (space.2.2 U).mp hu
  have find : ∃ n, M.mem n w ∧ ∃ a, M.mem a X ∧
      ∀ x, M.mem x X → Agree (M := M) n a x → (M.mem a U ↔ M.mem x U) := by
    by_cases h : ∃ a, M.mem a U
    · obtain ⟨a,ha⟩ := h
      obtain ⟨n,hn,near⟩ := op a ha
      exact ⟨n,hn,a,sub a ha,fun x hx eq => iff_of_true ha (near x hx eq)⟩
    · obtain ⟨e,_,he⟩ := space.1.1.1
      exact ⟨e,he,w,(space.2.1 w).mpr (fun _ => id),
        fun x _ _ => iff_of_false (fun k => h ⟨_,k⟩) (fun k => h ⟨_,k⟩)⟩
  obtain ⟨n,hn,a,ha,color⟩ := find
  obtain ⟨C,hc⟩ := cylinder_exists Z X n a
  obtain ⟨x,y,h,hy,flip,rx,ry⟩ := gh_single_flip_residual CM space n
    (C := C) ⟨n,hn,a,ha,hc⟩ dense
  obtain ⟨hx,ax⟩ := (hc x).mp h
  have xy : Agree (M := M) n x y := by
    intro i hi
    have ne : i ≠ n := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) n (eq ▸ hi)
    simpa [ne, Classical.not_not] using (flip i (bounded Z space hn i hi)).symm
  exact ⟨n,hn,x,y,hx,hy,flip,rx,ry,(color _ hx ax).symm.trans (color _ hy (ax.trans xy))⟩

/-- The single-bit obstruction only needs its trace on characteristic
reals. A Baire certificate for this one actual map suffices; in
particular, UB of the colored set would be impossible. -/
theorem gh_single_bit_color_not_ub (CM : M.Models ZFC)
    {R A d e : M.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (hd : M.mem d w) (he : M.mem e w)
    (color : ∀ n, M.mem n w → ∀ x y r s,
      GhSingleFlip (M := M) w n x y → Char (M := M) w d e x r → Char (M := M) w d e y s →
      (M.mem r A ↔ ¬ M.mem s A)) :
    ¬ UniversalBaire (M := M) w R A := by
  intro ub
  let Z := ZFC.models_zf_l CM
  obtain ⟨X,T,space⟩ := space_exists Z real.1
  obtain ⟨f,cont,bits⟩ := char_map Z space real hd he
  obtain ⟨F,dense,U,hu,law⟩ := ub X T f (topology Z space) cont
  obtain ⟨n,hn,x,y,hx,hy,flip,rx,ry,same⟩ := gh_same_open_single_flip CM space dense hu
  obtain ⟨r,hr,xr⟩ := cont.1.2.1 x hx
  obtain ⟨s,hs,ys⟩ := cont.1.2.1 y hy
  have diff := color n hn x y r s flip (bits x r xr) (bits y s ys)
  have agree {t v} (ht : M.mem t X) (hv : M.mem v R) (tv : Rd_entry_d t v f)
      (rt : ResidualPoint (M := M) w T F t) : M.mem t U ↔ M.mem v A := by
    refine (law t ht rt).trans ⟨?_,fun h => ⟨v,hv,tv,h⟩⟩
    rintro ⟨v',hv',tv',good⟩
    exact cont.1.2.2 t ht v' hv' v hv tv' tv ▸ good
  have clash := (agree hx hr xr rx).symm.trans (same.trans (agree hy hs ys ry))
  exact iff_not_self (clash.symm.trans diff)

#print axioms gh_single_bit_color_not_ub
#print axioms gh_single_flip_residual
#print axioms gh_same_open_single_flip
end UltimateL.Intro.Category
