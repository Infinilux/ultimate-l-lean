import UltimateL_WoodinGHWoodinTupleTruth

/-! Woodin 1.58 (2.1), the dense-prefix argument. If an accepted prefix
cannot reach the specified old dense set, use the single old code for
its bad-prefix shadow. The code is positive at the actual prefix; its
condition can be strengthened into the dense set. A realising word for
this strengthening contradicts precisely what the shadow code says. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive BooleanZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF) {w R S p F : M.Domain}
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "N" => hb_model_l Z p
set_option maxHeartbeats 2500000

theorem gh_woodin_tuple_dense_shadow (real : Baire_d J w R) (word : Fseq_space_d J w w S)
    (col : Fseq_space_d J w R F) {P O a D : N.Domain} (carrier : GhWoodinTupleCarrier Z w S p P.val)
    (order : GhWoodinTupleOrder Z w S p P.val O.val) (dense : Dense_d N P O P (fun q => N.mem q D) a)
    (ap : N.mem a P)
    {n s c : M.Domain} (nw : M.mem n w) (fs : Fn0_d n R s) (sa : GhWoodinTupleAt Z w S p a.val s)
    (hc : Hb_d p c) (valid : GhWideCode Z w S c)
    (read : ∀ v x, Fn0_d n R v → Rs_pack_d J w v x → (GhWideCodeRead Z w S c x ↔
      GhWoodinTupleAt Z w S p a.val v ∧ ∀ t, M.mem t F → M.MemberSubset v t →
        ∀ q : N.Domain, N.mem q D → ¬GhWoodinTupleAt Z w S p q.val t)) :
    ∃ t, M.mem t F ∧ M.MemberSubset s t ∧ ∃ q : N.Domain, N.mem q D ∧ GhWoodinTupleAt Z w S p q.val t := by
  apply Classical.byContradiction
  intro avoid
  obtain ⟨x,_,pack,_⟩ := rs_pack_exists_l Z real nw (fn0_function_l K fs)
  have yes : GhWideCodeRead Z w S c x :=
    (read s x fs pack).mpr ⟨sa,fun t tf st q qd hit => avoid ⟨t,tf,st,q,qd,hit⟩⟩
  obtain ⟨b,bp,accept⟩ := gh_woodin_tuple_condition Z real word carrier nw hc valid ⟨s,x,fs,pack,yes⟩
  let v : N.Domain := ⟨b,ha_trans_l P.property bp⟩
  let e := rowMap Z p
  let V := hb_model_zf_l Z p
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  have below : Below_d N P O P v a := by
    refine ⟨bp,fun eq => KP.mem_irrefl_d K P.val (congrArg Subtype.val eq ▸ bp),?_⟩
    apply (ent v a O).mpr ((order.2 b a.val).mpr ⟨bp,ap,?_⟩)
    intro t bt
    obtain ⟨r,z,fr,rt,pr,wit⟩ := (accept t).mp bt
    exact gh_woodin_tuple_monotone Z rt (((read r z fr pr).mp wit).1)
  obtain ⟨d,db,dD⟩ := dense v below
  obtain ⟨m,t,mw,ft,dt⟩ := gh_woodin_tuple_positive_witness Z real word carrier db.1
  have vt := ((order.2 d.val b).mp ((ent d v O).mp db.2.2)).2.2 t dt
  obtain ⟨r,z,fr,rt,pr,wit⟩ := (accept t).mp vt
  exact ((read r z fr pr).mp wit).2 t ((col t).mpr ⟨m,mw,fn0_function_l K ft⟩) rt d dD dt

#print axioms gh_woodin_tuple_dense_shadow
end UltimateL.Intro.RankMarker
