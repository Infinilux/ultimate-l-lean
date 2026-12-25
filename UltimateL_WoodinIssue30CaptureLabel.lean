import UltimateL_WoodinIssue30PairHulls
/-!
# Issue 30: real endpoint capture over arbitrary full-member maps

No external well-foundedness or countability, no upper choice, no
upper comparison of new projections, no assumption that ξ or S is
small in the source. The tree and the input are old. The index must
belong to the image. This theorem gives the *label*, not yet a
source chart at the same index.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30CaptureSide / issue30CaptureSide_m (a:5) bound in M using Z, I, Z.1 :=
  ⟪Formula.satisfies_isOmega_iff(a[0] ) ∧ Fseq_space_d(a[0] ,a[0] ,a[1] ) ∧
    Issue30Typed(a[0] ,a[2] ) ∧ Issue30Closed(a[0] ,a[2] ) ∧
    Issue30Fence(a[0] ,a[2] ,a[1] ) ∧
    Formula.satisfies_isFunctionFromTo_iff(a[3] ,a[0] ,a[0] ) ∧ KP.ord0_sat_l(a[4] )⟫

set_predicate Issue30RankSide / issue30RankSide_m (a:5) bound in M using Z, Z.1 :=
  ⟪Issue30AtRank(a[0] ,a[1] ,a[2] ,a[3] ,a[4] )⟫

set_predicate Issue30RealSide / issue30RealSide_m (a:2) bound in M using I, Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(a[1] ,a[0] ,a[0] )⟫

section
variable (C : M.Models ZFC) {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
local_alias "ZM" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP ZM)

set_option maxHeartbeats 1200000 in
theorem issue30_label_capture {w L S h ξ : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w w L)
    (typed : Issue30Typed ZM w S) (closed : Issue30Closed (M:=M) w S)
    (safe : Issue30Fence (M:=M) w S L) (fh : Structure.IsSetFunctionFromTo J h w w)
    (ox : M.IsOrdinal ξ)
    {y : N.Domain} (upper : Issue30AtRank ZN (k.map w) (k.map S) (k.map h) (k.map ξ) y) :
    ∃ z, Structure.IsSetFunctionFromTo J z w w ∧ k.map z = y := by
  let v (n : Nat) := [w,L,S,h,ξ].getD n w
  obtain ⟨A,B,CA,ZB,count,j,i,u,elA,elB,sq,inside,y',uy⟩ := issue30_pair_hulls C ZN k v y
  obtain ⟨w',ew⟩ := inside 0
  obtain ⟨L',eL⟩ := inside 1
  obtain ⟨S',eS⟩ := inside 2
  obtain ⟨h',eh⟩ := inside 3
  obtain ⟨ξ',ex⟩ := inside 4
  change i w' = w at ew
  change i L' = L at eL
  change i S' = S at eS
  change i h' = h at eh
  change i ξ' = ξ at ex
  let ZA := ZFC.models_zf_l CA
  let a : Env A 5 := ⟨fun n => [w',L',S',h',ξ'].get n,fun _ => w'⟩
  have down : Issue30CaptureSide ZA a.bound := by
    apply (issue30CaptureSide_sat_l ZA (ZF.modelsKP ZA) a).mp
    apply (elA _ issue30CaptureSide_m_freeClosed a).mpr
    apply (issue30CaptureSide_sat_l ZM (ZF.modelsKP ZM) (image_env_l i a)).mpr
    subst w L S h ξ
    exact ⟨hw,space,typed,closed,safe,fh,ox⟩
  obtain ⟨hw',sp',ty',cl',sf',fh',ox'⟩ := down
  let b : Env B 5 := ⟨fun n => [j.map w',j.map S',j.map h',j.map ξ',y'].get n,fun _ => y'⟩
  have projected : Issue30AtRank ZB (j.map w') (j.map S') (j.map h') (j.map ξ') y' := by
    change Issue30RankSide ZB b.bound
    apply (issue30RankSide_sat_l ZB b).mp
    apply (elB _ issue30RankSide_m_freeClosed b).mpr
    apply (issue30RankSide_sat_l ZN (image_env_l u b)).mpr
    change Issue30AtRank ZN (u (j.map w')) (u (j.map S')) (u (j.map h')) (u (j.map ξ')) (u y')
    rw [sq,sq,sq,sq,ew,eS,eh,ex,uy]
    exact upper
  obtain ⟨z',fz,ez⟩ := issue30_label_capture_countable CA ZB j count hw' sp' ty' cl' sf' fh' ox' projected
  refine ⟨i z',?_,(sq z').symm.trans ((congrArg u ez).trans uy)⟩
  let d : Env A 2 := ⟨fun n => [w',z'].get n, fun _ => z'⟩
  subst w
  change Issue30RealSide ZM (image_env_l i d).bound
  apply (issue30RealSide_sat_l ZM (image_env_l i d)).mp
  exact (elA _ issue30RealSide_m_freeClosed d).mp ((issue30RealSide_sat_l ZA d).mpr fz)
end

#print axioms issue30_label_capture
end UltimateL.Intro.WeakCollapse
