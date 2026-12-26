import YesMetaZFC.SetTheory.Descriptive.Borel.Relabel
import UltimateL_WoodinGHPresentedLengthBound

/-! Semantic pruning of an ordinal-addressed infinitary Boolean
diagram, after Larson §6.2. Union and complement-of-union at *every*
node are preserved, with no external recursion on a possibly
ill-founded ambient structure and without making choices of reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- A new contribution at child b of a: b succeeds and no earlier
child succeeds for this very x. The address b is an ordinal. -/
set_predicate GhFirstBooleanChild / ghFirstBooleanChild_m (T E N F a b x) in M using Z, Z.1, I :=
  ⟪b ∈ T ∧ rd_entry0_sat_l(b,a,E) ∧ ∃ V, bsem_sat_l(T,E,N,F,x,V) ∧ b ∈ V ∧
    ∀ d ∈ b, d ∈ T → rd_entry0_sat_l(d,a,E) → d ∉ V⟫

private theorem least_hit {T E N F a x V : M.Domain}
    (sem : Bsem_d I T E N F x V) (hit : ∃ b, M.mem b T ∧ Rd_entry_d b a E ∧ M.mem b V) :
    ∃ b, GhFirstBooleanChild Z T E N F a b x ∧ M.mem b V := by
  obtainₛ B,cut := ⟪b ∈ T | rd_entry0_sat_l(b,a,E) ∧ b ∈ V⟫
  obtain ⟨b,bt,be,bv⟩ := hit
  obtain ⟨m,mb,min⟩ := KP.mem_minimal_exists_d K ⟨b,(cut b).mpr ⟨bt,be,bv⟩⟩
  obtain ⟨mt,me,mv⟩ := (cut m).mp mb
  exact ⟨m,⟨mt,me,V,sem,mv,fun j jm jt je jv => min j ((cut j).mpr ⟨jt,je,jv⟩) jm⟩,mv⟩

private theorem cell_unique {κ T E N F a x b c : M.Domain} (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ)
    (wf : Wf_rel_d T E) (p : GhFirstBooleanChild Z T E N F a b x) (q : GhFirstBooleanChild Z T E N F a c x) : b=c := by
  obtain ⟨bt,ba,V,sv,bv,bfirst⟩ := p
  obtain ⟨ct,ca,W,sw,cw,cfirst⟩ := q
  obtain ⟨Y,_,uniq⟩ := bsem_exists_unique_l I Z wf N F x
  obtain rfl : W=V := (uniq W sw).trans (uniq V sv).symm
  rcases ord.compare_eq_l Z.1 (sub b bt) (sub c ct) with eq|bc|cb
  · exact eq
  · exact (cfirst b bc bt ba bv).elim
  · exact (bfirst c cb ct ca cw).elim

/-- One actual subrelation prunes the entire possibly uncountable
diagram simultaneously. Each retained edge has a nonempty disjoint
first-hit cell. All real inputs have exactly the original truth at
every node. No assumption restricting the amount of branching. -/
theorem gh_infinitary_boolean_prune {κ T E N F R : M.Domain} (ord : M.IsOrdinal κ)
    (sub : M.MemberSubset T κ) (wf : Wf_rel_d T E) :
    ∃ G, Wf_rel_d T G ∧
      (∀ b a, Rd_entry_d b a G ↔ M.mem a T ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z T E N F a b x) ∧
      (∀ x, M.mem x R → ∀ V, Bsem_d I T E N F x V ↔ Bsem_d I T G N F x V) ∧
      ∀ a b c x, GhFirstBooleanChild Z T E N F a b x → GhFirstBooleanChild Z T E N F a c x → b=c := by
  obtainₛ P,pr := ⟪T × T⟫ using I
  obtainₛ G,cut := ⟪p ∈ P | ∃ b ∈ T, ∃ a ∈ T, kpair0_sat_l(p,b,a) ∧
    ∃ x ∈ R, GhFirstBooleanChild(T,E,N,F,a,b,x)⟫
  have read b a : Rd_entry_d b a G ↔ M.mem a T ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z T E N F a b x := by
    constructor
    · rintro ⟨p,ba,pg⟩
      obtain ⟨_,b',_,a',at',ba',h⟩ := (cut p).mp pg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ba ba'
      exact ⟨at',h⟩
    · rintro ⟨at',x,xr,first⟩
      obtain ⟨p,ba⟩ := I.total b a
      exact ⟨p,ba,(cut p).mpr ⟨(pr p).mpr ⟨b,first.1,a,at',ba⟩,b,first.1,a,at',ba,x,xr,first⟩⟩
  have mono {b a} (h : Rd_entry_d b a G) : Rd_entry_d b a E := by
    obtain ⟨_,_,_,p⟩ := (read b a).mp h
    exact p.2.1
  have well : Wf_rel_d T G := by
    intro S st ne
    obtain ⟨a,as',minimal⟩ := wf S st ne
    exact ⟨a,as',fun b bs e => minimal b bs (mono e)⟩
  have up x (xr : M.mem x R) V (ev : Bsem_d I T E N F x V) : Bsem_d I T G N F x V := by
    have equiv a (at' : M.mem a T) :
        (∃ b, M.mem b T ∧ Rd_entry_d b a E ∧ M.mem b V) ↔ ∃ b, M.mem b T ∧ Rd_entry_d b a G ∧ M.mem b V := by
      constructor
      · intro yes
        obtain ⟨b,first,bv⟩ := least_hit Z ev yes
        exact ⟨b,first.1,(read b a).mpr ⟨at',x,xr,first⟩,bv⟩
      · rintro ⟨b,bt,h,bv⟩
        exact ⟨b,bt,mono h,bv⟩
    obtain ⟨L,U,ls,us,vs,vv⟩ := ev
    refine ⟨L,U,ls,us,vs,fun a at' => (vv a at').trans ?_⟩
    apply or_congr Iff.rfl
    apply or_congr
    · apply and_congr_right
      intro _
      constructor
      · exact fun h b bt ba bv => h b bt (mono ba) bv
      · intro h b bt ba bv
        obtain ⟨c,ct,ca,cv⟩ := (equiv a at').mp ⟨b,bt,ba,bv⟩
        exact h c ct ca cv
    · exact and_congr Iff.rfl (equiv a at')
  refine ⟨G,well,read,?_,fun _ _ _ _ h g => cell_unique Z ord sub wf h g⟩
  intro x xr V
  refine ⟨up x xr V,?_⟩
  intro sv
  obtain ⟨U,su,_⟩ := bsem_exists_unique_l I Z wf N F x
  obtain ⟨W,_,uniq⟩ := bsem_exists_unique_l I Z well N F x
  exact ((uniq U (up x xr U su)).trans (uniq V sv).symm) ▸ su

#print axioms gh_infinitary_boolean_prune
/-- At any node, enumerate arbitrarily many DISTINCT retained children
in any order. Their disjoint new contributions produce a real
surjection onto the full enumerating ordinal, with a fixed default
only outside these contributions. No witnesses are chosen at once. -/
theorem gh_pruned_child_prewellorder {κ T E N F R a G δ h : M.Domain}
    (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ) (wf : Wf_rel_d T E)
    (read : ∀ b a, Rd_entry_d b a G ↔ M.mem a T ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z T E N F a b x)
    (ne : ∃ d, M.mem d δ) (ix : M.IsSetInjectionFromTo I h δ T)
    (edges : ∀ i b, Rd_entry_d i b h → Rd_entry_d b a G) :
    ∃ f, M.IsSetFunctionFromTo I f R δ ∧ M.IsSetSurjectiveOnto I f R δ ∧
      ∀ i b x, Rd_entry_d i b h → M.mem x R → GhFirstBooleanChild Z T E N F a b x → Rd_entry_d x i f := by
  classical
  obtain ⟨z,zd⟩ := ne
  have uniq {i j x} (hi : ∃ b, Rd_entry_d i b h ∧ GhFirstBooleanChild Z T E N F a b x)
      (hj : ∃ b, Rd_entry_d j b h ∧ GhFirstBooleanChild Z T E N F a b x) : i=j := by
    obtain ⟨b,ib,bx⟩ := hi
    obtain ⟨c,jc,cx⟩ := hj
    obtain rfl := cell_unique Z ord sub wf bx cx
    exact ix.2 i j b ib jc
  obtainₛ (point) f,fn,law := ⟪x ∈ R ↦ i ∈ δ |
    (i ∈ δ ∧ ∃ b, rd_entry0_sat_l(i,b,h) ∧ GhFirstBooleanChild(T,E,N,F,a,b,x)) ∨
    (i = z ∧ ¬ (∃ j ∈ δ, ∃ b, rd_entry0_sat_l(j,b,h) ∧ GhFirstBooleanChild(T,E,N,F,a,b,x)))⟫ using I
  case value =>
    intro x _
    by_cases y : ∃ j, M.mem j δ ∧ ∃ b, Rd_entry_d j b h ∧ GhFirstBooleanChild Z T E N F a b x
    · obtain ⟨j,jd,b,jb,hx⟩ := y
      exact ⟨j,jd,.inl ⟨jd,b,jb,hx⟩,fun k h' => h'.elim (fun h' => uniq ⟨b,jb,hx⟩ h'.2)
        (fun h' => (h'.2 ⟨j,jd,b,jb,hx⟩).elim)⟩
    · exact ⟨z,zd,.inr ⟨rfl,y⟩,fun _ h' => h'.elim (fun h' => (y ⟨_,h'⟩).elim)
        (fun h' => h'.1.symm)⟩
  have hits i b x (ib : Rd_entry_d i b h) (xr : M.mem x R) (bx : GhFirstBooleanChild Z T E N F a b x) :
      Rd_entry_d x i f := (law x i).mpr ⟨xr,.inl ⟨ix.1.input_mem_of_pairMember ib,b,ib,bx⟩⟩
  refine ⟨f,fn,?_,hits⟩
  intro i id'
  obtain ⟨b,_,ib⟩ := ix.1.2.2 i id'
  obtain ⟨_,x,xr,bx⟩ := (read b a).mp (edges i b ib)
  exact ⟨x,xr,hits i b x ib xr bx⟩

#print axioms gh_pruned_child_prewellorder

/-- In the large-branch case the Wadge alternative has only its reverse
direction. The returned graph relates the original payoff itself to the
actual least-child ordinal ranks. We claim closed totality, not a
continuous selector extracted from an arbitrary closed relation. -/
theorem gh_large_pruned_branch_comparison {w R Iw B μ δ a G h κ T E N F : M.Domain}
    (real : Baire_d I w R) (fs : Fseq_space_d I w w Iw) (ad : AD_d I)
    (bound : ∀ α, GhClosedRankBelow Z R Iw B α → M.MemberSubset α μ)
    (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ) (wf : Wf_rel_d T E)
    (read : ∀ b a, Rd_entry_d b a G ↔ M.mem a T ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z T E N F a b x)
    (od : M.IsOrdinal δ) (large : M.mem μ δ) (ix : M.IsSetInjectionFromTo I h δ T)
    (edges : ∀ i b, Rd_entry_d i b h → Rd_entry_d b a G) :
    ∃ f H, M.IsSetFunctionFromTo I f R δ ∧ M.IsSetSurjectiveOnto I f R δ ∧
      (∀ i b x, Rd_entry_d i b h → M.mem x R → GhFirstBooleanChild Z T E N F a b x → Rd_entry_d x i f) ∧
      Wadge.Closed (M:=M) R Iw H ∧
      (∀ x, M.mem x R → ∃ y, M.mem y R ∧ ∃ z, M.mem z R ∧ Wadge.Triple (M:=M) H x y z) ∧
      ∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R → Wadge.Triple (M:=M) H x y z →
        (M.mem x B ↔ ¬ Wadge.Below (M:=M) f y z) := by
  obtain ⟨f,fn,onto,cell⟩ := gh_pruned_child_prewellorder Z ord sub wf read ⟨μ,large⟩ ix edges
  obtain ⟨Q,qp⟩ := Wadge.below_set Z R f
  obtain ⟨H,ch,alt⟩ := Wadge.alternative_of_ad Z real fs ad B Q
  rcases alt with ⟨total,forward⟩|⟨total,back⟩
  · have small := bound δ ⟨od,f,H,fn,onto,ch,total,fun x xr y yr z zr h =>
      (forward x xr y yr z zr h).trans (qp y yr z zr)⟩
    exact (KP.mem_irrefl_d K μ (small μ large)).elim
  · exact ⟨f,H,fn,onto,cell,ch,total,fun x xr y yr z zr h =>
      (back x xr y yr z zr h).trans (not_congr (qp y yr z zr))⟩

#print axioms gh_large_pruned_branch_comparison

end UltimateL.Intro.RankMarker
