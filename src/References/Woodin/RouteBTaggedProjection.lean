import RouteBSeparatedUnion

namespace UltimateL.HODSeat.RouteB
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Descriptive InnerModel
open YesMetaZFC.SetTheory.LargeCardinal Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w P Q H A T U C r F z i x q : M.Domain}

/-- Tag is the left coordinate of the letter at the designated natural.
Short words that do not reach that coordinate satisfy the guard. -/
set_predicate WordTag / wordTag_m (z i q) in M using I :=
  ⟪∀ v a b, Formula.satisfies_orderedPairMem_iff(z,v,q) →
    OrderedPairConvention.Interpretation.satisfies_code_iff(v,a,b) →
    Formula.satisfies_extensionalEq_iff_eq(a,i)⟫

set_predicate TrimRow / trimRow_m (H z i T U) in M using Z, Z.1, I :=
  ⟪∀ p, p ∈ U ↔ (p ∈ H ∧ p ∈ T ∧ WordTag(z,i,p))⟫

theorem wordTag_mono {p q : M.Domain} (h : WordTag Z z i q)
    (le : M.MemberSubset p q) : WordTag Z z i p := by
  intro v a b hv hb
  obtain ⟨s,hs,sp⟩ := hv
  exact h v a b ⟨s,hs,le s sp⟩ hb

theorem trim_row_tree (tree : Tree_d H T) (trim : TrimRow Z H z i T U) :
    Tree_d H U := by
  refine ⟨fun p h => ((trim p).mp h).1,?_⟩
  intro p pU s sH sp
  obtain ⟨_,pT,guard⟩ := (trim p).mp pU
  exact (trim s).mpr ⟨sH,tree.2 p pT s sH sp,wordTag_mono Z guard sp⟩

include Z in
theorem trim_row_exists (tree : Tree_d H T) :
    ∃ U, TrimRow Z H z i T U ∧ Tree_d H U := by
  obtainₛ U,read := ⟪p ∈ H | p ∈ T ∧ WordTag(z,i,p)⟫ using I
  exact ⟨U,read,trim_row_tree Z tree read⟩

theorem trim_row_unique {V : M.Domain} (u : TrimRow Z H z i T U)
    (v : TrimRow Z H z i T V) : U = V :=
  Z.1.eq_of_same_members U V fun p => (u p).trans (v p).symm

/-- A finite prefix reaching z suffices to read the whole-branch tag. -/
theorem wordTag_prefix {p n : M.Domain} (fp : M.IsSetFunctionFromTo I p n Q)
    (fq : M.IsSetFunction I q) (pq : M.MemberSubset p q) (zn : M.mem z n)
    (guard : WordTag Z z i p) : WordTag Z z i q := by
  intro v a b zv vb
  obtain ⟨v',_,zv'⟩ := fp.2.2 z zn
  obtain ⟨s,hs,sp⟩ := zv'
  have vq : M.PairMember I z v' q := ⟨s,hs,pq s sp⟩
  obtain rfl := fq.2 z v v' zv vq
  exact guard v a b ⟨s,hs,sp⟩ vb

theorem branch_trim_row (hw : M.IsOmega w) (space : Fseq_space_d I w Q H)
    (zw : M.mem z w) (fq : M.IsSetFunctionFromTo I q w Q)
    (trim : TrimRow Z H z i T U) :
    Branch_d H U q ↔ Branch_d H T q ∧ WordTag Z z i q := by
  constructor
  · intro b
    refine ⟨fun p ph pq => ((trim p).mp (b p ph pq)).2.1,?_⟩
    obtain ⟨n,sn,nw⟩ := hw.1.2 z zw
    obtain ⟨p,fp,pr,_⟩ := ds_prefix_l I Z hw fq nw
    have pq := (ds_restrict_iff_l I fp fq.1).mp pr
    exact wordTag_prefix Z fp fq.1 pq sn.predecessor_mem
      ((trim p).mp (b p ((space p).mpr ⟨n,nw,fp⟩) pq)).2.2
  · rintro ⟨b,t⟩ p ph pq
    exact (trim p).mpr ⟨ph,b p ph pq,wordTag_mono Z t pq⟩

theorem projection_trim_row (hw : M.IsOmega w) (space : Fseq_space_d I w Q H)
    (zw : M.mem z w) (trim : TrimRow Z H z i T U) :
    Tp_projection_d I w A Q H U x ↔
      Tp_projection_d I w A Q H T x ∧ M.PairMember I z i x := by
  have tag {q : M.Domain} (proj : M.IsLeftFunctionProjection I x q w A) :
      WordTag Z z i q ↔ M.PairMember I z i x := by
    constructor
    · intro g
      obtain ⟨a,_,za⟩ := proj.1.2.2 z zw
      obtain ⟨v,b,zv,vab⟩ := (proj.2 z a).mp za
      exact g v a b zv vab ▸ za
    · intro zi v a b zv vab
      exact proj.1.1.2 z a i ((proj.2 z a).mpr ⟨v,b,zv,vab⟩) zi
  constructor
  · rintro ⟨q,fq,b,proj⟩
    obtain ⟨bt,g⟩ := (branch_trim_row Z hw space zw fq trim).mp b
    exact ⟨⟨q,fq,bt,proj⟩,(tag proj).mp g⟩
  · rintro ⟨⟨q,fq,b,proj⟩,zi⟩
    exact ⟨q,fq,(branch_trim_row Z hw space zw fq trim).mpr ⟨b,(tag proj).mpr zi⟩,proj⟩

set_predicate TrimFamily / trimFamily_m (w H z F C) in M using Z, Z.1, I :=
  ⟪∀ U, U ∈ C ↔ ∃ i ∈ w, ∃ T, rd_entry0_sat_l(i,T,F) ∧ TrimRow(H,z,i,T,U)⟫

include Z in
theorem trim_family_exists (rows : ∀ i T, Rd_entry_d i T F → Tree_d H T) :
    ∃ C, TrimFamily Z w H z F C := by
  obtainₛ D,pow := ⟪𝒫(H)⟫
  obtainₛ C,read := ⟪U ∈ D | ∃ i ∈ w, ∃ T, rd_entry0_sat_l(i,T,F) ∧ TrimRow(H,z,i,T,U)⟫ using I
  exact ⟨C,fun U => (read U).trans ⟨And.right,fun ⟨i,iw,T,it,trim⟩ =>
    ⟨(pow U).mpr (trim_row_tree Z (rows i T it) trim).1,i,iw,T,it,trim⟩⟩⟩

include Z in
theorem tag_isolates_family (hw : M.IsOmega w) (zw : M.mem z w)
    (prod : M.IsCartesianProduct I Q A P) (space : Fseq_space_d I w Q H)
    (ff : M.IsSetFunction I F) (fam : TrimFamily Z w H z F C)
    (fq : M.IsSetFunctionFromTo I q w Q) : ∃ p, M.mem p H ∧ M.MemberSubset p q ∧
      ∀ t u, M.mem t C → M.mem u C → M.mem p t → M.mem p u → t=u := by
  obtain ⟨n,sn,nw⟩ := hw.1.2 z zw
  obtain ⟨p,fp,pr,_⟩ := ds_prefix_l I Z hw fq nw
  have pq := (ds_restrict_iff_l I fp fq.1).mp pr
  obtain ⟨v,vQ,zv⟩ := fp.2.2 z sn.predecessor_mem
  obtain ⟨a,_,b,_,vab⟩ := (prod v).mp vQ
  refine ⟨p,(space p).mpr ⟨n,nw,fp⟩,pq,?_⟩
  intro t u tc uc pt pu
  obtain ⟨i,_,T,it,trimt⟩ := (fam t).mp tc
  obtain ⟨j,_,S,js,trims⟩ := (fam u).mp uc
  have ai := ((trimt p).mp pt).2.2 v a b zv vab
  have aj := ((trims p).mp pu).2.2 v a b zv vab
  obtain rfl := ai.symm.trans aj
  have ti : M.PairMember I i T F := it
  have si : M.PairMember I i S F := js
  obtain rfl := ff.2 i T S ti si
  exact trim_row_unique Z trimt trims

include Z in
/-- Tags on the first (real) coordinate, not on the witness ordinal.
The rows need not already be pure clopen pieces; trimming them is exact.
There is one actual positive tree for the tagged disjoint union. -/
theorem tagged_projection_union (hw : M.IsOmega w) (zw : M.mem z w)
    (prod : M.IsCartesianProduct I Q A P) (space : Fseq_space_d I w Q H)
    (ff : M.IsSetFunction I F)
    (rows : ∀ i T, Rd_entry_d i T F → Tree_d H T) :
    ∃ S, Tree_d H S ∧ ∀ x, Tp_projection_d I w A Q H S x ↔
      ∃ i T, M.mem i w ∧ Rd_entry_d i T F ∧ M.PairMember I z i x ∧
        Tp_projection_d I w A Q H T x := by
  obtain ⟨C,fam⟩ := trim_family_exists Z (w:=w) (z:=z) rows
  have all U (uc : M.mem U C) : Tree_d H U := by
    obtain ⟨i,_,T,it,trim⟩ := (fam U).mp uc
    exact trim_row_tree Z (rows i T it) trim
  obtain ⟨S,tree,read⟩ := separated_union_tree Z all
  refine ⟨S,tree,fun x => (projection_separated_union Z hw space all read
    (fun q fq => tag_isolates_family Z hw zw prod space ff fam fq) x).trans ?_⟩
  constructor
  · rintro ⟨U,uc,proj⟩
    obtain ⟨i,iw,T,it,trim⟩ := (fam U).mp uc
    obtain ⟨p,zi⟩ := (projection_trim_row Z hw space zw trim).mp proj
    exact ⟨i,T,iw,it,zi,p⟩
  · rintro ⟨i,T,iw,it,zi,p⟩
    obtain ⟨U,trim,_⟩ := trim_row_exists Z (z:=z) (i:=i) (rows i T it)
    exact ⟨U,(fam U).mpr ⟨i,iw,T,it,trim⟩,
      (projection_trim_row Z hw space zw trim).mpr ⟨p,zi⟩⟩

#print axioms trim_row_exists
#print axioms branch_trim_row
#print axioms projection_trim_row
#print axioms trim_family_exists
#print axioms tag_isolates_family
#print axioms tagged_projection_union
end UltimateL.HODSeat.RouteB

