import ColumnSplitterTrees
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrefixComparable / prefixComparable_m (s t) in M := ⟪s ⊆ t ∨ t ⊆ s⟫
set_predicate PosTestLocal / posTestLocal_m (a s) in M :=
  ⟪∀ d ∈ a,∃ t ∈ d,PrefixComparable(s,t)⟫
set_predicate NegTestLocal / negTestLocal_m (a s) in M :=
  ⟪∀ d ∈ a,¬ PrefixTestHit(s,d)⟫

include Z in
theorem finite_words_bound {w F d : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w F) (sub : M.MemberSubset d F) (finite : Finite_d J w d) :
    ∃ m,M.mem m w ∧ ∀ t,M.mem t d → ∃ n,M.mem n m ∧ M.IsSetFunctionFromTo J t n w := by
  obtainₛ (point) H,hf,hr := ⟪t ∈ d ↦ n ∈ w | n ∈ w ∧ Fn0_d(n,w,t)⟫ using J
  case total =>
    intro t td
    obtain ⟨n,nw,tf⟩ := (space t).mp (sub t td)
    exact ⟨n,nw,fn0_of_function_l K tf⟩
  case unique =>
    intro t td n m h₁ h₂
    exact h₁.2.domain_eq_l Z.1 h₂.2
  obtain ⟨D,dr⟩ := ZF.exists_range_of_setFunction Z J hf.1 hf.2.1
  have fD : M.IsSetFunctionFromTo J H d D := ⟨hf.1,hf.2.1,fun t td=>by
    obtain ⟨n,nw,tn⟩ := hf.2.2 t td
    exact ⟨n,(dr n).mpr ⟨t,tn⟩,tn⟩⟩
  have dfin := ZF.finite_image_l J Z hw finite fD (fun n nd=>by
    obtain ⟨t,tn⟩ := (dr n).mp nd; exact ⟨t,hf.input_mem_of_pairMember tn,tn⟩)
  have dw : M.MemberSubset D w := fun n nd=>by obtain ⟨t,tn⟩ := (dr n).mp nd; exact hf.output_mem_of_pairMember tn
  obtain ⟨m,mw,bound⟩ : ∃ m,M.mem m w ∧ M.MemberSubset D m := by
    by_cases ne : ∃ n,M.mem n D
    · obtain ⟨a,ad,max⟩ := ZF.finite_max_l J Z hw (hw.isOrdinal K) dfin dw ne
      obtain ⟨m,ms,mw⟩ := hw.1.2 a (dw a ad)
      exact ⟨m,mw,fun n nd=>(ms n).mpr ((max n nd).imp id (fun eq=>by subst n; exact fun _=>Iff.rfl))⟩
    · obtain ⟨o,oe,ow⟩ := hw.1.1
      exact ⟨o,ow,fun n nd=>(ne ⟨n,nd⟩).elim⟩
  refine ⟨m,mw,?_⟩
  intro t td
  obtain ⟨n,nw,tn⟩ := hf.2.2 t td
  exact ⟨n,bound n ((dr n).mpr ⟨t,tn⟩),fn0_function_l K ((hr t n).mp tn).2.2⟩

include Z in
theorem prefix_compare_down {w F s t q : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w F) (sF : M.mem s F) (tF : M.mem t F) (qF : M.mem q F)
    (qs : M.MemberSubset q s) (comp : PrefixComparable (M:=M) s t) :
    PrefixComparable (M:=M) q t :=
  comp.elim (fun st=>.inl (fun x xq=>st x (qs x xq)))
    (fun ts=>word_prefix_comparable Z hw space qF tF sF qs ts)

include Z in
theorem actual_local_positive_tree {w F X a t : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w w F)
    (xset : ∀ d,M.mem d X → M.MemberSubset d F ∧ Finite_d J w d)
    (asub : M.MemberSubset a X) (tF : M.mem t F) :
    ∃ S,Tree_d F S ∧
      ∀ s,M.mem s S ↔ M.mem s F ∧ PrefixComparable s t ∧ PosTestLocal a s := by
  obtainₛ S,sr := ⟪s ∈ F | PrefixComparable(s,t) ∧ PosTestLocal(a,s)⟫
  refine ⟨S,⟨fun s ss=>((sr s).mp ss).1,?_⟩,sr⟩
  intro s ss q qF qs
  obtain ⟨sF,comp,pos⟩ := (sr s).mp ss
  refine (sr q).mpr ⟨qF,prefix_compare_down Z hw space sF tF qF qs comp,?_⟩
  intro d da
  obtain ⟨t',td,tcomp⟩ := pos d da
  exact ⟨t',td,prefix_compare_down Z hw space sF ((xset d (asub d da)).1 t' td) qF qs tcomp⟩

include Z in
theorem actual_local_negative_tree {w F a t : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w w F) (tF : M.mem t F) :
    ∃ S,Tree_d F S ∧ ∀ s,M.mem s S ↔ M.mem s F ∧ PrefixComparable s t ∧ NegTestLocal a s := by
  obtainₛ S,sr := ⟪s ∈ F | PrefixComparable(s,t) ∧ NegTestLocal(a,s)⟫
  refine ⟨S,⟨fun s ss=>((sr s).mp ss).1,?_⟩,sr⟩
  intro s ss q qF qs
  obtain ⟨sF,comp,neg⟩ := (sr s).mp ss
  exact (sr q).mpr ⟨qF,prefix_compare_down Z hw space sF tF qF qs comp,
    fun d da ⟨r,rd,rq⟩=>neg d da ⟨r,rd,fun x xr=>qs x (rq x xr)⟩⟩

include Z in
theorem subset_same_domain {w n s t : M.Domain} (sf : M.IsSetFunctionFromTo J s n w)
    (tf : M.IsSetFunctionFromTo J t n w) (st : M.MemberSubset s t) : s=t := by
  apply Z.1.eq_of_same_members s t
  intro p
  refine ⟨st p,?_⟩
  intro pt
  obtain ⟨i,x,px⟩ := tf.1.1 p pt
  obtain ⟨y,yw,iy⟩ := sf.2.2 i (tf.input_mem_of_pairMember ⟨p,px,pt⟩)
  obtain ⟨q,qy,qs⟩ := iy
  obtain rfl := tf.1.2 i x y ⟨p,px,pt⟩ ⟨q,qy,st q qs⟩
  exact kpair_unique_l M Z.1 qy px ▸ qs

include Z in
theorem branch_through_cone {w F S t y : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w F) (tF : M.mem t F)
    (yf : M.IsSetFunctionFromTo J y w w) (path : Branch_d F S y)
    (read : ∀ s,M.mem s S → PrefixComparable (M:=M) s t) : M.MemberSubset t y := by
  obtain ⟨n,nw,tf⟩ := (space t).mp tF
  obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw yf nw
  have sy := (ds_restrict_iff_l J sf yf.1).mp sr
  have sc := path s ((space s).mpr ⟨n,nw,sf⟩) sy
  have eq : s=t := (read s sc).elim (subset_same_domain Z sf tf) (fun ts=>(subset_same_domain Z tf sf ts).symm)
  exact eq ▸ sy

include Z in
theorem positive_tree_branch_tests {w F X S a t y : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w F) (xset : ∀ d,M.mem d X → M.MemberSubset d F ∧ Finite_d J w d)
    (asub : M.MemberSubset a X) (tF : M.mem t F) (yf : M.IsSetFunctionFromTo J y w w)
    (path : Branch_d F S y)
    (read : ∀ s,M.mem s S ↔ M.mem s F ∧ PrefixComparable s t ∧ PosTestLocal a s) :
    M.MemberSubset t y ∧ ∀ d,M.mem d a → PrefixTestHit (M:=M) y d := by
  refine ⟨branch_through_cone Z hw space tF yf path (fun s ss=>((read s).mp ss).2.1),?_⟩
  intro d da
  obtain ⟨m,mw,bound⟩ := finite_words_bound Z hw space (xset d (asub d da)).1 (xset d (asub d da)).2
  obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw yf mw
  have sy := (ds_restrict_iff_l J sf yf.1).mp sr
  obtain ⟨u,ud,comp⟩ := ((read s).mp (path s ((space s).mpr ⟨m,mw,sf⟩) sy)).2.2 d da
  refine ⟨u,ud,?_⟩
  rcases comp with su|us
  · obtain ⟨n,nm,uf⟩ := bound u ud
    obtain ⟨x,xw,nx⟩ := sf.2.2 n nm
    obtain ⟨p,pp,ps⟩ := nx
    exact (KP.mem_irrefl_d K n (uf.input_mem_of_pairMember ⟨p,pp,su p ps⟩)).elim
  · exact fun x xu=>sy x (us x xu)

include Z in
theorem negative_tree_branch_tests {w F X S a t y : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w F) (xset : ∀ d,M.mem d X → M.MemberSubset d F ∧ Finite_d J w d)
    (asub : M.MemberSubset a X) (tF : M.mem t F) (yf : M.IsSetFunctionFromTo J y w w)
    (path : Branch_d F S y)
    (read : ∀ s,M.mem s S ↔ M.mem s F ∧ PrefixComparable s t ∧ NegTestLocal a s) :
    M.MemberSubset t y ∧ ∀ d,M.mem d a → ¬ PrefixTestHit (M:=M) y d := by
  refine ⟨branch_through_cone Z hw space tF yf path (fun s ss=>((read s).mp ss).2.1),?_⟩
  rintro d da ⟨u,ud,uy⟩
  have uF := (xset d (asub d da)).1 u ud
  exact ((read u).mp (path u uF uy)).2.2 d da ⟨u,ud,fun _ h=>h⟩

#print axioms actual_local_positive_tree
#print axioms positive_tree_branch_tests
#print axioms negative_tree_branch_tests
end UltimateL.RouteCol
