import UBFixedPresentedRawDiagram
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000
attribute [local irreducible] kc_valid_t gh_real_hc_root_t vpRawPin

/-- Actual raw name validity, not a schema postulate. -/
theorem vp_raw_valid_pc {w R θ z f g A:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (ze:∀u,¬M.mem u z) (zw:M.mem z w) (idx:Kc_index_d I w f g)
    (pres:GhPresented Z w R θ A) :
    VpNameTest Z w R θ (fun v:Fin 1→M.Domain=>∃x,Kh_counted_d w x∧Kh_name_d w z f g (v 0) x) := by
  intro v names
  let par:Fin 2→M.Domain:=fun i=>[f,g].get i
  have pr:∀i,M.mem (par i) R:=Fin.cases ((real.2 f).mpr (fn0_function_l K idx.fst))
    (Fin.cases ((real.2 g).mpr (fn0_function_l K idx.snd)) (fun i=>i.elim0))
  let slot:Fin 3→Sum (Fin 1) (Fin 2):=Fin.cases (.inr 0) (Fin.cases (.inr 1) (fun _=>.inl 0))
  have pc:=pointclass_parameters Z real ad dc th pres kc_valid_t 2 1 v names par pr slot
  apply gh_pc_congr Z pc
  intro x xf
  have pR: M.mem (v x 0) R:=(real.2 _).mpr (fn0_function_l K ((names 0).2.2 x xf))
  have envEq:(fun i:Fin 3=>(slot i).elim (v x) par)=(fun i:Fin 3=>[f,g,v x 0].get i):=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  rw [envEq]
  constructor
  · intro h
    exact kc_valid_name_l Z real.1 dc ze zw (fun r=>(real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩)
      idx pR ((uniform_unread_truth kc_valid_t uniform_guard_codes_unread.1 A z R _).mp h)
  · rintro ⟨a,_,nm⟩
    exact (uniform_unread_truth kc_valid_t uniform_guard_codes_unread.1 A z R _).mpr (named_valid Z real ze zw idx pR nm)

/-- Literal real y is recognized by its true raw HC name, also in
an arbitrary relative SCS pointclass. No synthetic root is used. -/
theorem vp_raw_literal_real_pc {w R θ z f g A:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (ze:∀u,¬M.mem u z) (zw:M.mem z w) (idx:Kc_index_d I w f g)
    (pres:GhPresented Z w R θ A) :
    GhBinaryTest Z w R θ (fun p y=>Kh_name_d w z f g p y) := by
  intro p y pn yn
  let vars (t:M.Domain):Fin 2→M.Domain:=fun i=>[p t,y t].get i
  let par:Fin 2→M.Domain:=fun i=>[f,g].get i
  have pr:∀i,M.mem (par i) R:=Fin.cases ((real.2 f).mpr (fn0_function_l K idx.fst))
    (Fin.cases ((real.2 g).mpr (fn0_function_l K idx.snd)) (fun i=>i.elim0))
  let slot:Fin 4→Sum (Fin 2) (Fin 2):=Fin.cases (.inl 0) (Fin.cases (.inl 1) Sum.inr)
  have pc:=pointclass_parameters Z real ad dc th pres (vpRawPin (m:=4) 2 3 0 1) 2 2 vars
    (Fin.cases pn (Fin.cases yn (fun i=>i.elim0))) par pr slot
  apply gh_pc_congr Z pc
  intro x xf
  have pp:M.mem (p x) R:=(real.2 _).mpr (fn0_function_l K (pn.2.2 x xf))
  have yy:M.mem (y x) R:=(real.2 _).mpr (fn0_function_l K (yn.2.2 x xf))
  have envEq:(fun i:Fin 4=>(slot i).elim (vars x) par)=(fun i:Fin 4=>[p x,y x,f,g].get i):=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  rw [envEq]
  exact vp_raw_pin_read Z real dc ze zw idx _ 2 3 rfl rfl 0 1 pp yy

#print axioms vp_raw_valid_pc
#print axioms vp_raw_literal_real_pc
end UltimateL.RouteCol
