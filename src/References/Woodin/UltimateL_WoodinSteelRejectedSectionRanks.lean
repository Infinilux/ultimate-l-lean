import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionRank
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonRanks

/-! The direct Steel section-rank argument. A single external-to-the-pool
sequence of rank representatives is produced by failure of the ordinary
tree projection. It is independent of the measure pool and its numbering. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => kp_pair_l (ZF.modelsKP Z)

private set_predicate DirectValue / directValue_m (s C J α v a) in M using Z.1 :=
  ⟪(∃ q ∈ C, Td_zip_d(s,v,q) ∧ rd_entry0_sat_l(q,a,J)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(a,α) ∧ ¬ ∃ q ∈ C, Td_zip_d(s,v,q))⟫

private set_predicate DirectRow / directRow_m (w P θ x C J α n f) in M :=
  ⟪∃ X s, Rq_words_d(n,P,X) ∧ Fn0_d(n,w,s) ∧ s ⊆ x ∧ Fn0_d(X,θ,f) ∧
    ∀ v ∈ X, ∀ a, rd_entry0_sat_l(v,a,f) ↔ DirectValue(s,C,J,α,v,a)⟫

/-- This sequence does not use any choice of rows from a tower; it can
therefore be applied to all externally enumerated measures afterwards. -/
structure SteelSectionReps (w P Q T θ x S F : M.Domain) : Prop where
  function : Fn0_d w S F
  typed : ∀ n f, Rd_entry_d n f F → ∃ X, Rq_words_d n P X ∧ Fn0_d X θ f
  drop : ∀ n m f g, Rd_entry_d n f F → Rd_entry_d m g F → M.mem n m →
    ∀ t E, Td_section_test_d w P Q T x t m E → ∀ v, M.mem v E → Rq_drop_at_d n P θ f g v

include Z in
theorem steel_rejected_section_representatives (CM : M.Models ZFC) {w P Q A T θ x : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct K Q w P) (words : Fseq_space_d K w Q A)
    (tree : Tree_d A T) (oθ : M.IsOrdinal θ) (budget : ¬ M.CardinalLessOrEqual K θ A)
    (fx : Fn0_d w w x) (no : ¬ Tp_projection_d K w w Q A T x) :
    ∃ S F, SteelSectionReps (M:=M) w P Q T θ x S F := by
  let k := ZF.modelsKP Z
  obtain ⟨C,sec⟩ := mh_section_exists_l Z.1 (ZF.separation_exists_d Z) w Q T x
  have treeC := sec.tree_l Z words tree
  have none q (fq : M.IsSetFunctionFromTo K q w Q) (br : Branch_d A C q) : False :=
    no ⟨q,(mh_branch_iff_l Z hw words).mp ((sec.branch_l Z hw words fq fx).mp br)⟩
  obtain ⟨α,J,aθ,rank⟩ := rq_tree_rank_bounded_l Z CM hw words treeC oθ budget (fun q fq => none q fq)
  have below := oθ.transitive.memberSubset aθ
  have xf := fn0_function_l k fx
  let ρ : Env M 7 := ⟨fun i => [α,J,C,x,θ,P,w].get i,fun _ => w⟩
  let ψ : BinarySchema 7 := {code := closedₛ (directRow_m (.bound 8) (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read n f : ψ.denote ρ n f ↔ DirectRow (M:=M) w P θ x C J α n f := readₛ directRow_sat_l (Z:=Z) Z.1 ..
  obtain ⟨S,F,ff,graph⟩ := ZFC.collect_choice_l K CM ψ ρ w (fun n nw => by
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l K Z hw xf nw
    obtainₛ X,xx := ⟪n ⟶ P⟫ using K
    have total v : ∃ a, DirectValue (M:=M) s C J α v a := by
      by_cases h : ∃ q, M.mem q C ∧ Td_zip_d s v q
      · obtain ⟨q,qC,zip⟩ := h
        obtain ⟨a,_,qa⟩ := rank.function.2.1 q qC
        exact ⟨a,.inl ⟨q,qC,zip,qa⟩⟩
      · exact ⟨α,.inr ⟨rfl,h⟩⟩
    have uniq v a b (va : DirectValue (M:=M) s C J α v a) (vb : DirectValue (M:=M) s C J α v b) : a = b := by
      rcases va with ⟨q,qC,z,qa⟩ | ⟨ea,na⟩
      · rcases vb with ⟨r,rC,z',rb⟩ | ⟨_,nb⟩
        · obtain ⟨_,_,qf⟩ := (words q).mp (treeC.1 q qC)
          obtain ⟨_,_,rf⟩ := (words r).mp (treeC.1 r rC)
          have eq := qf.1.1.eq_of_pairMember_iff Z.1 rf.1.1 (fun i p => (z i p).trans (z' i p).symm)
          exact (fn0_function_l k rank.function).1.2 q a b qa (eq.symm ▸ rb)
        · exact (nb ⟨q,qC,z⟩).elim
      · exact vb.elim (fun ⟨q,qC,z,_⟩ => (na ⟨q,qC,z⟩).elim) (fun h => ea.trans h.1.symm)
    obtainₛ g, gf, law := ⟪v ∈ X ↦ a ∈ θ | DirectValue(s,C,J,α,v,a)⟫ using K
    case bound =>
      exact fun _ a _ h => h.elim (fun ⟨_,_,_,qa⟩ => below a (rank.function.bound_l qa).2) (fun h => h.1.symm ▸ aθ)
    exact ⟨g,(read n g).mpr ⟨X,s,(rq_words_l Z).mpr xx,fn0_of_function_l k sf,
      (ds_restrict_iff_l K sf xf.1).mp cut,fn0_of_function_l k gf,
      fun v hv a => (law v a).trans (and_iff_right hv)⟩⟩)
  have row {n f} (nf : Rd_entry_d n f F) := (read n f).mp (graph n f nf)
  refine ⟨S,F,fn0_of_function_l k ff,?_,?_⟩
  · intro n f nf
    obtain ⟨X,_,xx,_,_,gf,_⟩ := row nf
    exact ⟨X,xx,gf⟩
  · intro n m f g nf mg nm t E test v vE
    obtain ⟨X,s,xx,fs,sx,_,read₀⟩ := row nf
    obtain ⟨Y,r,yy,fr,rx,_,read₁⟩ := row mg
    obtain ⟨_,Y',r',_,_,yy',fr',rx',sect⟩ := test
    obtain rfl := ((ds_restrict_iff_l K (fn0_function_l k fr') xf.1).mpr rx').eq Z.1
      ((ds_restrict_iff_l K (fn0_function_l k fr) xf.1).mpr rx)
    obtain ⟨vY,q,qT,fq,zq⟩ := (sect v).mp vE
    have vfn := (yy' v).mp vY
    have nw := ff.input_mem_of_pairMember nf
    have mw := ff.input_mem_of_pairMember mg
    have sub := (hw.isOrdinal k).mem mw |>.transitive.memberSubset nm
    have sr := ds_prefix_mono_l K (fn0_function_l k fs) (fn0_function_l k fr).1
      ((ds_restrict_iff_l K (fn0_function_l k fs) xf.1).mpr sx)
      ((ds_restrict_iff_l K (fn0_function_l k fr) xf.1).mpr rx) sub
    have qC : M.mem q C := by
      apply (sec.2 q qT).mpr
      refine ⟨m,mw,fq,?_⟩
      intro i im a _ ia
      obtain ⟨a',_,ia'⟩ := fr.2.1 i im
      have eq := xf.1.2 i a' a (ia'.elim (fun z h => ⟨z,h.1,rx z h.2⟩)) ia
      subst a'
      obtain ⟨b,_,ib⟩ := vfn.2.1 i im
      obtain ⟨p,ab⟩ := K.total a b
      have ip := (zq i p).mpr ⟨a,b,ia',ib,ab⟩
      obtain ⟨s,sp,bs⟩ := (kpair_union_l M ab b).mpr (.inr rfl)
      exact ⟨p,(fq.bound_l ip).2,ip,s,sp,b,bs,ab⟩
    obtainₛ u, cut := ⟪v ↾ n⟫ using K
    have uf := cut.isSetFunctionFromTo (fn0_function_l k vfn) sub
    have fu := fn0_of_function_l k uf
    have uv := (ds_restrict_iff_l K uf (fn0_function_l k vfn).1).mp cut
    obtain ⟨p,fp,zp⟩ := td_zip_exists_l Z pair fs fu
    have pq := (zp.subset_l Z fs fu fp zq).mpr ⟨sr,uv⟩
    have pC := treeC.2 q qC p ((words p).mpr ⟨n,nw,fn0_function_l k fp⟩) pq
    obtain ⟨a,aa,pa⟩ := rank.function.2.1 p pC
    obtain ⟨b,ba,qb⟩ := rank.function.2.1 q qC
    have diff : p ≠ q := fun eq => KP.mem_irrefl_d k n
      ((fn0_function_l k fp).2.1.eq Z.1 (eq.symm ▸ (fn0_function_l k fq).2.1) ▸ nm)
    exact ⟨u,fu,uv,a,below a aa,b,below b ba,(read₀ u ((xx u).mpr fu) a).mpr (.inl ⟨p,pC,zp,pa⟩),
      (read₁ v ((yy v).mpr vfn) b).mpr (.inl ⟨q,qC,zq,qb⟩),rank.proper p q a b pa qb pq diff⟩

#print axioms steel_rejected_section_representatives
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
