import UltimateL_Intro_GameBattle

/-!
# Three-move coordinates for the Wadge game

Player I produces one real on even turns. Player II produces a pair
of reals by playing one paired digit on each odd turn.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Play / play_m (L H J R r x y z) in M using I :=
  ⟪Re_d(L,r,x) ∧ ∃ p ∈ R, Re_d(H,r,p) ∧ Rp_d(J,y,z,p)⟫

end

variable (Z : M.Models ZF) (w R T L H J : M.Domain)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Game : Prop where
  reals : Baire_d I w R
  finite : Fseq_space_d I w w T
  turns : Turns Z w L H
  pair : Descriptive.Npair_d I w J

variable {Z w R T L H J} {r x y z σ : M.Domain} (g : Game Z w R T L H J)

include g

theorem Game.read (hr : M.mem r R) :
    ∃ x, M.mem x R ∧ ∃ y, M.mem y R ∧ ∃ z, M.mem z R ∧ Play I L H J R r x y z := by
  have fr := (g.reals.2 r).mp hr
  obtain ⟨x,fx,ex⟩ := re_exists_l I Z g.turns.left.1 fr
  obtain ⟨p,fp,ep⟩ := re_exists_l I Z g.turns.right.1 fr
  obtain ⟨y,z,fy,fz,yp⟩ := rp_decode_l I Z g.pair fp
  exact ⟨x,(g.reals.2 x).mpr fx,y,(g.reals.2 y).mpr fy,z,(g.reals.2 z).mpr fz,
    ex,p,(g.reals.2 p).mpr fp,ep,yp⟩

theorem Game.realize (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R) :
    ∃ r, M.mem r R ∧ Play I L H J R r x y z := by
  obtain ⟨p,fp,yp⟩ := rp_exists_l I Z g.pair ((g.reals.2 y).mp hy) ((g.reals.2 z).mp hz)
  obtain ⟨r,fr,ex,ep⟩ := g.turns.join ((g.reals.2 x).mp hx) fp
  exact ⟨r,(g.reals.2 r).mpr fr,ex,p,(g.reals.2 p).mpr fp,ep,yp⟩

theorem Game.unique {x' y' z' : M.Domain}
    (hy : M.mem y R) (hz : M.mem z R) (hy' : M.mem y' R) (hz' : M.mem z' R)
    (h : Play I L H J R r x y z) (h' : Play I L H J R r x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨ex,p,_,ep,yp⟩ := h
  obtain ⟨ex',p',_,ep',yp'⟩ := h'
  obtain rfl := re_unique_l I Z.1 ep ep'
  exact ⟨re_unique_l I Z.1 ex ex',rp_injective_l I Z.1 g.pair
    ((g.reals.2 y).mp hy) ((g.reals.2 z).mp hz)
    ((g.reals.2 y').mp hy') ((g.reals.2 z').mp hz') yp yp'⟩

theorem Game.first (fs : M.IsSetFunctionFromTo I σ T w)
    (hy : M.mem y R) (hz : M.mem z R) :
    ∃ x, M.mem x R ∧ ∃ r, M.mem r R ∧ Play I L H J R r x y z ∧
      Gm_follows_d I true w σ r := by
  obtain ⟨p,fp,yp⟩ := rp_exists_l I Z g.pair ((g.reals.2 y).mp hy) ((g.reals.2 z).mp hz)
  obtain ⟨s,fs',_,ep⟩ := g.turns.join fp fp
  obtain ⟨r,fr,follow,acts⟩ := battle Z true g.reals.1 g.finite fs fs'
  obtain ⟨x,fx,ex⟩ := re_exists_l I Z g.turns.left.1 fr
  refine ⟨x,(g.reals.2 x).mpr fx,r,(g.reals.2 r).mpr fr,
    ⟨ex,p,(g.reals.2 p).mpr fp,restrict_by (Z := Z) g.turns.right.1 fr fp ?_,yp⟩,follow⟩
  intro i n a en ea
  obtain ⟨m,em,ma⟩ := (ep.2 i a).mp ea
  obtain rfl := g.turns.right.1.1.2 i n m en em
  exact acts n (g.turns.right.1.output_mem_of_pairMember en) (g.turns.odd i n en) a ma

theorem Game.second (fs : M.IsSetFunctionFromTo I σ T w) (hx : M.mem x R) :
    ∃ y, M.mem y R ∧ ∃ z, M.mem z R ∧ ∃ r, M.mem r R ∧ Play I L H J R r x y z ∧
      Gm_follows_d I false w σ r := by
  have fx := (g.reals.2 x).mp hx
  obtain ⟨s,fs',ex,_⟩ := g.turns.join fx fx
  obtain ⟨r,fr,follow,acts⟩ := battle Z false g.reals.1 g.finite fs fs'
  obtain ⟨p,fp,ep⟩ := re_exists_l I Z g.turns.right.1 fr
  obtain ⟨y,z,fy,fz,yp⟩ := rp_decode_l I Z g.pair fp
  refine ⟨y,(g.reals.2 y).mpr fy,z,(g.reals.2 z).mpr fz,r,(g.reals.2 r).mpr fr,
    ⟨restrict_by (Z := Z) g.turns.left.1 fr fx ?_,p,(g.reals.2 p).mpr fp,ep,yp⟩,follow⟩
  intro i n a en ea
  obtain ⟨m,em,ma⟩ := (ex.2 i a).mp ea
  obtain rfl := g.turns.left.1.1.2 i n m en em
  exact acts n (g.turns.left.1.output_mem_of_pairMember en) (g.turns.even i n en) a ma

end UltimateL.Intro.Wadge
