import UltimateL_WoodinGHSuslinNarrow
import UltimateL_WoodinGHBlockOrder
import UltimateL_WoodinGHRankLabels
import UltimateL_WoodinSteelTaggedUnion
import UltimateL_WoodinGHUnionLevels

/-! Countable union of arbitrary one-sided ordinary ordinal projections in
the object model. The tag is on the ordinal witnesses, not on the input
real. Internal DC, not an external choice of trees, supplies the family. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem tag_alphabet {w θ P : M.Domain} (hw : M.IsOmega w) (ot : M.IsOrdinal θ)
    (prod : M.IsCartesianProduct J P w θ) :
    ∃ κ D, M.IsOrdinal κ ∧ M.IsSetInjectionFromTo J D P κ := by
  obtain ⟨O,_,_,wo,_⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z J (hw.isOrdinal K)
    (show M.MemberSubset w w from fun _ => id)
  obtain ⟨S,so,_⟩ := gh_block_order Z wo ot prod
  obtain ⟨κ,typ,_⟩ := ZF.wellOrderType_existsUnique Z J so
  have ok := typ.isOrdinal Z J so
  obtain ⟨d,collapse,ran⟩ := typ
  exact ⟨κ,d,ok,⟨⟨collapse.1,collapse.2.1,fun p pp => ((collapse.2.1 p).mp pp).imp
    fun b pb => ⟨(ran b).mpr ⟨p,pb⟩,pb⟩⟩,collapse.isSetInjective Z J so⟩⟩

private set_predicate GhPositiveRowTag / ghPositiveRowTag_m (D i s) in M :=
  ⟪∀ j z, rd_entry0_sat_l(j,z,s) → ∃ a l p b,
    kpair0_sat_l(z,a,l) ∧ kpair0_sat_l(p,i,b) ∧ rd_entry0_sat_l(p,l,D)⟫

private set_predicate GhPositiveRowTree / ghPositiveRowTree_m (w Y H D W i T) in M using Z, Z.1, J :=
  ⟪Tree_d(H,T) ∧ (∀ s ∈ T, GhPositiveRowTag(D,i,s)) ∧
    ∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Y,H,T,x) ↔ rd_entry0_sat_l(i,x,W))⟫

private theorem tag_row {w θ B i κ P Y H D W p : M.Domain} (hw : M.IsOmega w)
    (ip : M.mem i w) (pt : M.MemberSubset p θ)
    (prod : M.IsCartesianProduct J P w θ) (inj : M.IsSetInjectionFromTo J D P κ)
    (py : M.IsCartesianProduct J Y w κ) (hs : Fseq_space_d J w Y H)
    (tree : GhOrdinaryProjection Z w p B)
    (law : ∀ x, Fn0_d w w x → (M.mem x B ↔ Rd_entry_d i x W)) :
    ∃ U, GhPositiveRowTree Z w Y H D W i U := by
  obtain ⟨Q,S,T,pq,ss,tt,read⟩ := tree
  obtainₛ (point) E,ef,gr := ⟪b ∈ p ↦ c ∈ κ | ∃ j, kpair0_sat_l(j,i,b) ∧ rd_entry0_sat_l(j,c,D)⟫ using J
  case value =>
    intro b bp
    obtain ⟨j,hj⟩ := J.total i b
    obtain ⟨c,ck,jc⟩ := inj.1.2.2 j ((prod j).mpr ⟨i,ip,b,pt b bp,hj⟩)
    exact ⟨c,ck,⟨j,hj,jc⟩,fun u ⟨j',j'b,j'u⟩ => inj.1.1.2 _ _ _ jc (J.unique hj j'b ▸ j'u)⟩
  have ei : M.IsSetInjectionFromTo J E p κ := by
    refine ⟨ef,?_⟩
    intro b b' c bc b'c
    obtain ⟨_,j,ji,jc⟩ := (gr b c).mp bc
    obtain ⟨_,j',j'i,j'c⟩ := (gr b' c).mp b'c
    obtain rfl := inj.2 j j' c jc j'c
    exact (J.injective ji j'i).2
  obtain ⟨e,ce⟩ := exists_coord_inj Z pq py ei
  obtain ⟨U,ut,uf,project⟩ := recode_tree_of_inj Z hw ce ss hs tt
  refine ⟨U,ut,?_,fun x xf => (project x).trans ((read x xf).trans (law x xf))⟩
  intro s su j z jz
  obtain ⟨_,t,_,rec⟩ := (uf s).mp su
  obtain ⟨y,_,yz⟩ := (rec.2 j z).mp jz
  obtain ⟨_,_,a,b,l,_,zl,bl⟩ := (ce.graph y z).mp yz
  obtain ⟨_,p',pi,pl⟩ := (gr b l).mp bl
  exact ⟨a,l,p',b,zl,pi,pl⟩

set_option maxHeartbeats 2000000 in
/-- Internal ordinary one-sided Suslin sets are closed under any internal
omega-indexed union. The component alphabets may be unrelated; no tree
for a negative row and no global scale or witness reflection is assumed. -/
theorem gh_positive_omega_union {w R θ W T : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (dc : Dc_d J w)
    (each : ∀ i, M.mem i w → ∀ B, GhIndexCell (M:=M) R W i B →
      ∃ p, M.IsOrdinal p ∧ GhOrdinaryProjection Z w p B)
    (union : GhIndexUnion (M:=M) R W w T) :
    ∃ κ, M.IsOrdinal κ ∧ GhOrdinaryProjection Z w κ T := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z J w θ
  obtain ⟨κ,D,ok,inj⟩ := tag_alphabet Z real.1 th.1 prod
  obtain ⟨Y,py⟩ := ZF.exists_cartesianProduct Z J w κ
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z real.1 Y
  have row i (iw : M.mem i w) : ∃ U, GhPositiveRowTree Z w Y H D W i U := by
    obtain ⟨B,cell⟩ := gh_index_cell Z R W i
    obtain ⟨p,op,tree⟩ := each i iw B cell
    obtain ⟨p',pt,t'⟩ := gh_small_suslin_projection Z real th op tree
    exact tag_row Z real.1 iw (th.1.transitive.memberSubset pt) prod inj py hs t' fun x xf =>
      (cell x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))
  let φ : BinarySchema 5 := ⟨closedₛ ghPositiveRowTree_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let env : Env M 5 := ⟨fun j => [w,Y,H,D,W].get j,fun _ => w⟩
  have sat i U : φ.denote env i U ↔ GhPositiveRowTree Z w Y H D W i U := by
    simp only [φ,schema_read,ghPositiveRowTree_sat_l Z]
    rfl
  obtain ⟨C,F,ff,all⟩ := gh_countable_collect Z real.1 dc φ env (by
    intro i iw
    obtain ⟨U,u⟩ := row i iw
    exact ⟨U,(sat i U).mpr u⟩)
  have good i U (iu : Rd_entry_d i U F) := (sat i U).mp (all i U iu)
  obtainₛ Family,memF := ⟪U ∈ C | ∃ i ∈ w, rd_entry0_sat_l(i,U,F)⟫
  have tr U (uF : M.mem U Family) : Tree_d H U := by
    obtain ⟨_,i,_,iu⟩ := (memF U).mp uF
    exact (good i U iu).1
  have separate : SeparatedTreeTags (M:=M) Family := by
    intro U uF V vF s su sv nonempty
    obtain ⟨_,i,_,iu⟩ := (memF U).mp uF
    obtain ⟨_,j,_,jv⟩ := (memF V).mp vF
    obtain ⟨a,as'⟩ := nonempty
    obtain ⟨_,_,fs⟩ := (hs s).mp ((tr U uF).1 s su)
    obtain ⟨n,z,az⟩ := fs.1.1 a as'
    have nz : Rd_entry_d n z s := ⟨a,az,as'⟩
    obtain ⟨b,l,p,c,zl,pi,pl⟩ := (good i U iu).2.1 s su n z nz
    obtain ⟨b',l',p',c',zl',pj,p'l⟩ := (good j V jv).2.1 s sv n z nz
    obtain ⟨_,rfl⟩ := J.injective zl zl'
    obtain rfl := inj.2 p p' l pl p'l
    obtain ⟨rfl,_⟩ := J.injective pi pj
    exact (fn0_function_l K ff).1.2 i U V iu jv
  obtain ⟨S,sum,st⟩ := tagged_tree_union_exists Z tr
  refine ⟨κ,ok,Y,H,S,py,hs,st,?_⟩
  intro x xf
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  apply (tagged_union_projection Z real.1 hs tr separate sum).trans
  refine Iff.trans ?_ ((union x).trans (and_iff_right xr)).symm
  constructor
  · rintro ⟨U,uF,prj⟩
    obtain ⟨_,i,iw,iu⟩ := (memF U).mp uF
    exact ⟨i,iw,((good i U iu).2.2 x xf).mp prj⟩
  rintro ⟨i,iw,ix⟩
  obtain ⟨U,uc,iu⟩ := ff.2.1 i iw
  exact ⟨U,(memF U).mpr ⟨uc,i,iw,iu⟩,((good i U iu).2.2 x xf).mpr ix⟩

#print axioms gh_positive_omega_union
end UltimateL.Intro.RankMarker