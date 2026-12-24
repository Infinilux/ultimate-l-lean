import UltimateL_WoodinSteelSharpTraceWindow
/-! The image of the set of indices on which two inner representatives
satisfy an atom is precisely its outer truth fibre. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

noncomputable def image_rep {κ : N.Domain} (f : Nu_rep_m J κ) : Nu_rep_m I (e.map κ) where
  graph := e.map f.graph
  function := KP.kp_function_image_l K₀ K e.map e.inj e.full f.function
  domain := by
    obtain ⟨A,ran⟩ := ZF.exists_range_of_setFunction W J f.function f.domain
    have fn : N.IsSetFunctionFromTo J f.graph κ A :=
      ⟨f.function,f.domain,fun i ik => (f.total_l J ik).imp fun y iy => ⟨(ran y).mpr ⟨i,iy⟩,iy⟩⟩
    exact (KP.kp_function_from_to_image_l K₀ K e.map e.inj e.full fn).2.1

include Z in
private theorem test_atom {κ A : N.Domain} {U : M.Domain}
    (ultra : Maximal_d (ℳ:=M) (e.map κ) U) {R : N.Domain → N.Domain → Prop} {P : M.Domain → M.Domain → Prop}
    (abs : ∀ x y, P (e.map x) (e.map y) ↔ R x y) (f g : Nu_rep_m J κ)
    (test : ∀ i, N.mem i A ↔ N.mem i κ ∧ ∃ x y, Rd_entry_d i x f.graph ∧ Rd_entry_d i y g.graph ∧ R x y) :
    Nu_pred_atom_d J (fun a => M.mem (e.map a) U) R f g ↔
      Nu_atom_d I U P (image_rep W Z e f) (image_rep W Z e g) := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  let f' := image_rep W Z e f
  let g' := image_rep W Z e g
  constructor
  · rintro ⟨D,du,read⟩
    refine ⟨e.map D,du,fun z zd => ?_⟩
    obtain ⟨i,id,rfl⟩ := (e.full D z).mp zd
    obtain ⟨x,y,ix,iy,ok⟩ := read i id
    exact ⟨e.map x,e.map y,(ent _ _ _).mp ix,(ent _ _ _).mp iy,(abs _ _).mpr ok⟩
  · rintro ⟨E,eu,read⟩
    have sub : M.MemberSubset E (e.map A) := by
      intro z ze
      obtain ⟨i,ik,rfl⟩ := (e.full κ z).mp (ultra.1.1 E eu z ze)
      obtain ⟨x,fx⟩ := f.total_l J ik
      obtain ⟨y,gy⟩ := g.total_l J ik
      obtain ⟨x',y',hx,hy,ok⟩ := read (e.map i) ze
      have ex := f'.function.2 _ _ _ hx ((ent i x f.graph).mp fx)
      have ey := g'.function.2 _ _ _ hy ((ent i y g.graph).mp gy)
      exact e.mem.mpr ((test i).mpr ⟨ik,x,y,fx,gy,(abs x y).mp (ex ▸ ey ▸ ok)⟩)
    refine ⟨A,ultra.1.2.2.1 E (e.map A) eu sub ?_,fun i ia => ((test i).mp ia).2⟩
    intro z za
    obtain ⟨i,ia,rfl⟩ := (e.full A z).mp za
    exact e.mem.mpr (((test i).mp ia).1)

include Z in
theorem trace_member_atom {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (e.map κ) U)
    (f g : Nu_rep_m J κ) :
    Nu_pred_atom_d J (fun a => M.mem (e.map a) U) N.mem f g ↔
      GhNuMem (M:=M) U (e.map f.graph) (e.map g.graph) := by
  let F := f.graph
  let G := g.graph
  obtainₛ A,read := ⟪i ∈ κ | GhEdgeAt(F,G,i)⟫
  exact test_atom W Z e ultra (fun _ _ => e.mem) f g read

include Z in
theorem trace_eq_atom {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (e.map κ) U)
    (f g : Nu_rep_m J κ) :
    Nu_pred_atom_d J (fun a => M.mem (e.map a) U) Eq f g ↔
      GhNuEq (M:=M) U (e.map f.graph) (e.map g.graph) := by
  let F := f.graph
  let G := g.graph
  obtainₛ A,read := ⟪i ∈ κ | ∃ x y, rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(i,y,G) ∧ GhEqual(x,y)⟫
  exact (test_atom W Z e ultra (fun _ _ => e.inj.eq_iff) f g read).trans (gh_nu_eq_iff Z).symm

end UltimateL.Intro.RankMarker.SteelCaseTwo
