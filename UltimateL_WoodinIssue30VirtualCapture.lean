import UltimateL_WoodinIssue30Genuine
/-!
# Issue 30: exact collapse reading of an upper label

The source need not itself have a chart at ξ; ξ may be uncountable
there. The same first-order virtual reading nonetheless gives exactly
the prescribed upper label, with no other possible label.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


section
variable (C : M.Models ZFC) {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
local_alias "ZM" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP ZM)

set_option maxHeartbeats 1200000 in
theorem issue30_virtual_capture {w L S h ξ : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w w L)
    (typed : Issue30Typed ZM w S) (closed : Issue30Closed (M:=M) w S)
    (safe : Issue30Fence (M:=M) w S L) (fh : Structure.IsSetFunctionFromTo J h w w)
    (ox : M.IsOrdinal ξ)
    {y : N.Domain} (upper : Issue30AtRank ZN (k.map w) (k.map S) (k.map h) (k.map ξ) y) :
    ∃ z, k.map z = y ∧ ∀ r, Issue30Virtual ZM w S h ξ r ↔ r = z := by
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
  have read : ∀ r, Issue30Virtual ZA w' S' h' ξ' r ↔ r = z' := by
    refine issue30_virtual_iff_of_digits ZA hw' ox' fz ?_
    intro δ P R su seq O ord d i'
    have digits := issue30_possible_digit_iff CA ZB j count hw' sp' ty' cl' sf' fh' ox' su
      seq O ord projected d i'
    rw [← ez] at digits
    exact digits.trans (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP ZA))
      ZB.1 d i' z').symm
  refine ⟨i z',(sq z').symm.trans ((congrArg u ez).trans uy),?_⟩
  let d : Env A 6 := ⟨fun n => [w',L',S',h',ξ',z'].get n, fun _ => z'⟩
  subst w S h ξ
  change Issue30VirtualRead ZM (image_env_l i d).bound
  apply (issue30VirtualRead_sat_l ZM (image_env_l i d)).mp
  exact (elA _ issue30VirtualRead_m_freeClosed d).mp ((issue30VirtualRead_sat_l ZA d).mpr read)

end

#print axioms issue30_virtual_capture
end UltimateL.Intro.WeakCollapse
