import UltimateL_WoodinGHLarsonDeadlineTree
import UltimateL_SteelForcingLift
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedFiberProjection
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity

/-! Turn a genuine countable finite-check table into a usual ordinal
Suslin tree. The antecedent identifies the payoff with the checked paths;
this module does not supply a generic code or prove the gameplay
equivalence asserted in Larson 9.4. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
private theorem larson_assoc_preserves_left {w C P X f q v z x : M.Domain}
    (ff : M.IsSetFunctionFromTo J f C P) (qf : M.IsSetFunctionFromTo J q w C)
    (read : ∀ p r, Rd_entry_d p r f → ∃ a b m l c,
      J.Codes l a b ∧ J.Codes p l m ∧ J.Codes c b m ∧ J.Codes r a c)
    (rec : Fseq_recode_d J f q v) (left : M.IsLeftFunctionProjection J z q w X) :
    M.IsLeftFunctionProjection J x z w w ↔ M.IsLeftFunctionProjection J x v w w := by
  have same i a :
      (∃ l b, Rd_entry_d i l z ∧ J.Codes l a b) ↔ (∃ r c, Rd_entry_d i r v ∧ J.Codes r a c) := by
    constructor
    · rintro ⟨l,b,il,lab⟩
      obtain ⟨p,m,ip,plm⟩ := (left.2 i l).mp il
      obtain ⟨r,_,pr⟩ := ff.2.2 p (qf.output_mem_of_pairMember ip)
      obtain ⟨a',b',_,l',c,lab',plm',_,rac⟩ := read p r pr
      have ll := (J.injective plm' plm).1
      have lread : J.Codes l a' b' := ll ▸ lab'
      have e := (J.injective lread lab).1
      exact ⟨r,c,(rec.2 i r).mpr ⟨p,ip,pr⟩,e ▸ rac⟩
    · rintro ⟨r,c,ir,rac⟩
      obtain ⟨p,ip,pr⟩ := (rec.2 i r).mp ir
      obtain ⟨a',b,m,l,_,lab,plm,_,rac'⟩ := read p r pr
      have e := (J.injective rac' rac).1
      exact ⟨l,b,(left.2 i l).mpr ⟨p,m,ip,plm⟩,e ▸ lab⟩
  exact ⟨fun h => ⟨h.1,fun i a => (h.2 i a).trans (same i a)⟩,
    fun h => ⟨h.1,fun i a => (h.2 i a).trans (same i a).symm⟩⟩

include Z in
private theorem larson_rebracket_projection {w A X C B V H R P F T : M.Domain}
    (hw : M.IsOmega w) (left : M.IsCartesianProduct J X w A)
    (src : M.IsCartesianProduct J C X w) (right : M.IsCartesianProduct J R A w)
    (dst : M.IsCartesianProduct J P w R) (old : Fseq_space_d J w C H)
    (words : Fseq_space_d J w P F) (tree : Tree_d H T)
    (checks : ∀ z, Fn0_d w X z →
      (Tp_projection_d J w X C H T z ↔ GhLarsonAllChecks w X B V z)) :
    ∃ U, Tree_d F U ∧ ∀ x,
      (Tp_projection_d J w w P F U x ↔ ∃ z, Fn0_d w X z ∧
        M.IsLeftFunctionProjection J x z w w ∧ GhLarsonAllChecks w X B V z) := by
  obtain ⟨f,bj,assoc⟩ := ZF.exists_associatedCartesianProduct_l Z J left src right dst
  obtain ⟨U,ut,pull⟩ := td_fiber_tree_image_l Z old words tree bj
  have graph p r (pr : Rd_entry_d p r f) := ((assoc p r).mp pr).2
  refine ⟨U,ut,fun x => ?_⟩
  constructor
  · rintro ⟨v,vf,vb,vx⟩
    obtain ⟨g,ig,inv⟩ := ZF.exists_inverseBijectionWithPairs Z J bj
    obtain ⟨q,qf,vq⟩ := ZF.fseq_compose_l J Z ig.1.1 vf
    have qv : Fseq_recode_d J f q v := by
      refine ⟨vf.1.1,fun i y => ⟨?_,?_⟩⟩
      · intro iy
        obtain ⟨p,_,yp⟩ := ig.1.1.2.2 y (vf.output_mem_of_pairMember iy)
        exact ⟨p,(vq.2 i p).mpr ⟨y,iy,yp⟩,(inv y p).mp yp⟩
      · rintro ⟨p,ip,py⟩
        obtain ⟨y',iy',yp⟩ := (vq.2 i p).mp ip
        exact bj.1.1.1.2 p y' y ((inv y' p).mp yp) py ▸ iy'
    have qb := (pull.branch_l J Z hw bj.1.1 old words qf qv).mpr vb
    obtain ⟨d,ld⟩ := tp_left_l J Z src
    obtain ⟨z,zf,qz⟩ := ZF.fseq_compose_l J Z ld.1 qf
    have zleft := (ld.projection_l J Z qf).mp qz
    have xleft := (larson_assoc_preserves_left Z bj.1.1 qf graph qv zleft).mpr vx
    have zfn := fn0_of_function_l K zf
    exact ⟨z,zfn,xleft,(checks z zfn).mp ⟨q,qf,qb,zleft⟩⟩
  · rintro ⟨z,zf,xz,accept⟩
    obtain ⟨q,qf,qb,zleft⟩ := (checks z zf).mpr accept
    obtain ⟨v,vf,qv⟩ := ZF.fseq_compose_l J Z bj.1.1 qf
    have vb := (pull.branch_l J Z hw bj.1.1 old words qf qv).mp qb
    exact ⟨v,vf,vb,(larson_assoc_preserves_left Z bj.1.1 qf graph qv zleft).mp xz⟩

include Z in
/-- The notation here is definitionally the ordinary projection package
`GhOrdinaryProjection Z w κ E` in UltimateL_WoodinGHVoteChartedBoundary.
Only the raw witness alphabet A must inject into κ; it need not be ordinal. -/
theorem gh_larson_ordinal_projection_of_prefix_table {w κ A X B V E : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (small : M.CardinalLessOrEqual J A κ) (left : M.IsCartesianProduct J X w A)
    (meaning : ∀ x, Fn0_d w w x → (M.mem x E ↔
      ∃ z, Fn0_d w X z ∧ M.IsLeftFunctionProjection J x z w w ∧ GhLarsonAllChecks w X B V z)) :
    ∃ Q S T, M.IsCartesianProduct J Q w κ ∧ Fseq_space_d J w Q S ∧ Tree_d S T ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q S T x ↔ M.mem x E) := by
  obtain ⟨C,src⟩ := ZF.exists_cartesianProduct Z J X w
  obtain ⟨H,old⟩ := ZF.fseq_space_exists_l J Z hw C
  obtain ⟨T,tree,checks⟩ := gh_larson_closed_deadline_projection Z (B:=B) (V:=V) hw src old
  obtain ⟨R,right⟩ := ZF.exists_cartesianProduct Z J A w
  obtain ⟨P,dst⟩ := ZF.exists_cartesianProduct Z J w R
  obtain ⟨F,words⟩ := ZF.fseq_space_exists_l J Z hw P
  obtain ⟨U,ut,project⟩ := larson_rebracket_projection Z hw left src right dst old words tree checks
  obtain ⟨j,ji⟩ := ZF.infinite_product_l J Z hw inf small inf.2 right
  obtain ⟨Q,qp⟩ := ZF.exists_cartesianProduct Z J w κ
  obtain ⟨S,ss⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨_,chart⟩ := exists_coord_inj Z dst qp ji
  obtain ⟨T',tree',_,norm⟩ := recode_tree_of_inj Z hw chart words ss ut
  exact ⟨Q,S,T',qp,ss,tree',fun x xf => (norm x).trans ((project x).trans (meaning x xf).symm)⟩

include Z in
/-- Specialize to a play letter and a filter bit. No old projection,
closed-fiber theorem, choice scheme, or projective determinacy is an input. -/
theorem gh_larson_ordinal_projection_of_filter_bit_table {w κ A X B V E I : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (bits : M.MemberSubset I w) (playbit : M.IsCartesianProduct J A κ I)
    (left : M.IsCartesianProduct J X w A)
    (meaning : ∀ x, Fn0_d w w x → (M.mem x E ↔
      ∃ z, Fn0_d w X z ∧ M.IsLeftFunctionProjection J x z w w ∧ GhLarsonAllChecks w X B V z)) :
    ∃ Q S T, M.IsCartesianProduct J Q w κ ∧ Fseq_space_d J w Q S ∧ Tree_d S T ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q S T x ↔ M.mem x E) := by
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z J bits
  obtain ⟨g,gi⟩ := inf.2
  have bitSmall : M.CardinalLessOrEqual J I κ := ZF.exists_compositionInjection Z J fi gi
  have kSmall : M.CardinalLessOrEqual J κ κ :=
    ZF.exists_inclusionInjection Z J (show M.MemberSubset κ κ from fun _ => id)
  exact gh_larson_ordinal_projection_of_prefix_table Z hw inf
    (ZF.infinite_product_l J Z hw inf kSmall bitSmall playbit) left meaning

include Z in
/-- Form the actual rectangular check table from any fixed internal
first-order test on a requirement number and a finite input word. -/
theorem gh_larson_prefix_table_of_schema {n : Nat} (w B : M.Domain)
    (test : BinarySchema n) (ρ : Env M n) :
    ∃ V, ∀ i t, Rd_entry_d i t V ↔ M.mem i w ∧ M.mem t B ∧ test.denote ρ i t := by
  obtainₛ U,join := ⟪w ∪ B⟫
  obtain ⟨C,_,read⟩ := ZF.exists_setRelationOn_of_denote Z J test ρ U
  obtainₛ V,cut := ⟪p ∈ C | ∃ i ∈ w, ∃ t ∈ B, kpair0_sat_l(p,i,t)⟫
  refine ⟨V,fun i t => ⟨?_,?_⟩⟩
  · rintro ⟨p,pit,pv⟩
    obtain ⟨pc,i',iw,t',tb,pit'⟩ := (cut p).mp pv
    obtain ⟨e,f⟩ := J.injective pit pit'
    exact ⟨e.symm ▸ iw,f.symm ▸ tb,((read i t).mp ⟨p,pit,pc⟩).2.2⟩
  · rintro ⟨iw,tb,ok⟩
    obtain ⟨p,pit,pc⟩ := (read i t).mpr ⟨(join i).mpr (.inl iw),(join t).mpr (.inr tb),ok⟩
    exact ⟨p,pit,(cut p).mpr ⟨pc,i,iw,t,tb,pit⟩⟩

include Z in
/-- Variant with a formula instead of a pre-existing table. The actual
table is produced by ZF Separation, with no assumption of an old tree. -/
theorem gh_larson_ordinal_projection_of_finite_schema {n : Nat} {w κ A X B E I : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (bits : M.MemberSubset I w) (playbit : M.IsCartesianProduct J A κ I)
    (left : M.IsCartesianProduct J X w A) (test : BinarySchema n) (ρ : Env M n)
    (meaning : ∀ x, Fn0_d w w x → (M.mem x E ↔
      ∃ z, Fn0_d w X z ∧ M.IsLeftFunctionProjection J x z w w ∧
        ∀ i, M.mem i w → ∃ m, M.mem m w ∧
          ∃ t, M.mem t B ∧ Fn0_d m X t ∧ M.MemberSubset t z ∧ test.denote ρ i t)) :
    ∃ Q S T, M.IsCartesianProduct J Q w κ ∧ Fseq_space_d J w Q S ∧ Tree_d S T ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q S T x ↔ M.mem x E) := by
  obtain ⟨V,read⟩ := gh_larson_prefix_table_of_schema Z w B test ρ
  apply gh_larson_ordinal_projection_of_filter_bit_table Z (V:=V) hw inf bits playbit left
  intro x xf
  refine (meaning x xf).trans ⟨?_,?_⟩
  · rintro ⟨z,zf,xz,tests⟩
    refine ⟨z,zf,xz,fun i iw => ?_⟩
    obtain ⟨m,mw,t,tb,tf,tz,ok⟩ := tests i iw
    exact ⟨m,mw,t,tb,tf,tz,(read i t).mpr ⟨iw,tb,ok⟩⟩
  · rintro ⟨z,zf,xz,tests⟩
    refine ⟨z,zf,xz,fun i iw => ?_⟩
    obtain ⟨m,mw,t,tb,tf,tz,it⟩ := tests i iw
    exact ⟨m,mw,t,tb,tf,tz,((read i t).mp it).2.2⟩

#print axioms gh_larson_ordinal_projection_of_prefix_table
#print axioms gh_larson_ordinal_projection_of_filter_bit_table
#print axioms gh_larson_prefix_table_of_schema
#print axioms gh_larson_ordinal_projection_of_finite_schema
end UltimateL.Intro.RankMarker
