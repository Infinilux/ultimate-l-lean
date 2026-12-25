import UltimateL_WoodinIssue30TwinGround
/-!
# Actual matched extension with equality of the two real objects

Use the exact pullback of an arbitrary ground presentation of the
usual collapse. No equality of order codes with junk is presumed.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric
namespace TwinGround
variable {C} (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK
local_alias "G" => F.genericFilter
variable {A P R : F.W.Domain}
local_alias "E" => extension_l F.W zW P R P G

section
variable {N : Structure.{0}} (D : N.Models ZFC)
local_alias "z" => ZFC.models_zf_l D
local_alias "h" => ZF.modelsKP z
local_alias "J" => kp_pair_l h

set_predicate Data / data_m (t:2) bound in N using J,h,z.1 :=
  ⟪Formula.satisfies_isOmega_iff(t[0] ) ∧ KP.ord0_sat_l(t[1] ) ∧
    ∀ a ∈ t[1] , ∃ κ ∈ t[1] , Formula.satisfies_isCardinal_iff(κ) ∧ a ∈ κ⟫
end

theorem facts (C : M.Models ZFC) (hw : M.IsOmega w) (od : M.IsOrdinal Λ)
    (cof : CofinalCardinals C Λ) :
    F.W.IsOmega F.n ∧ F.W.IsOrdinal F.l ∧ CofinalCardinals F.cw F.l := by
  let a : Env M 2 := ⟨fun i => [w,Λ].get i,fun _ => w⟩
  let t : Env F.W 2 := ⟨fun i => [F.n,F.l].get i,fun _ => F.n⟩
  have eq : image_env_l F.π t = image_env_l F.μ a := by
    unfold image_env_l
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases F.omega (Fin.cases F.height (fun i => i.elim0))),
      funext fun _ => F.omega⟩
  apply (data_sat_l F.cw t).mp
  apply (F.ground _ data_m_freeClosed t).mpr
  rw [eq]
  exact (F.diag _ data_m_freeClosed a).mp ((data_sat_l C a).mpr ⟨hw,od,cof⟩)

theorem change_order (L : Levy zW F.n F.l A P R) :
    F.N.MemberSubset F.H (F.u.map P) ∧ Generic_d F.W P R P G := by
  have eq := (((as_standard zW).mpr L).unique ((as_standard zW).mpr F.poset)).2
  subst P
  have law p q : Entry_d F.W p q R ↔ Entry_d F.W p q F.R :=
    (L.order p q).trans (F.poset.order p q).symm
  have g : Generic_d F.W F.P F.R F.P G := F.generic
  refine ⟨F.sub,g.proper,g.inhabited,?_,?_,?_⟩
  · exact fun p q gp hq pq => g.upward p q gp hq ((law p q).mp pq)
  · intro p q gp gq
    obtain ⟨r,gr,rp,rq⟩ := g.directed p q gp gq
    exact ⟨r,gr,(law _ _).mpr rp,(law _ _).mpr rq⟩
  · intro p gp D dense
    apply g.meets p gp D
    intro q hq
    obtain ⟨r,⟨hr,nr,rq⟩,rd⟩ := dense q ⟨hq.1,hq.2.1,(law _ _).mpr hq.2.2⟩
    exact ⟨r,⟨hr,nr,(law _ _).mp rq⟩,rd⟩

theorem realize (hw : F.W.IsOmega F.n) (od : F.W.IsOrdinal F.l)
    (cof : CofinalCardinals F.cw F.l) (L : Levy zW F.n F.l A P R) :
    Generic_d F.W P R P G ∧ ∃ (d : FullMap E F.N) (U : E.Domain),
      (∀ a x, Gval_d F.W P R P G a x → d.map x = F.u.map a) ∧
      ReadsStar F.cw F.n F.l P R G U ∧ d.map U = F.v.map F.Q := by
  obtain ⟨sub,gen⟩ := F.change_order L
  obtain ⟨d,base⟩ := HasRange.extension zN zW F.u F.range sub (Levy.poset zW L) gen
  obtain ⟨o,empty⟩ := KP.exists_empty kW
  obtain ⟨r,star⟩ := name_exists zW L hw empty od
  obtain ⟨U,_,read⟩ := StarName.value F.cw L hw od cof empty star gen
  refine ⟨gen,d,U,base,read,zN.1.eq_of_same_members _ _ ?_⟩
  intro x
  exact (d.full U x).trans ((exists_congr fun y => and_congr (read y) Iff.rfl).trans
    ((F.agreed x).trans (star_image zN F.u F.cw L hw od gen d base x)).symm)

theorem with_real_object (C : M.Models ZFC) (hw : M.IsOmega w)
    (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ) (cof : Unbounded C Λ)
    (ψ : Rt_form_m 4) (pack : M.Domain) :
    ∃ F : TwinGround M w Λ pack,
      let Z' := ZFC.models_zf_l F.cw
      let T := extension_l F.W Z' F.P F.R F.P F.genericFilter
      ∃ (d : FullMap T F.N) (U : T.Domain),
        (∀ a x, Gval_d F.W F.P F.R F.P F.genericFilter a x → d.map x = F.u.map a) ∧
        ReadsStar F.cw F.n F.l F.P F.R F.genericFilter U ∧ d.map U = F.v.map F.Q := by
  obtain ⟨F⟩ := twin_ground C hw lim wl cof ψ pack
  obtain ⟨omega,ord,unb⟩ := F.facts C hw lim.1 (cofinal_of_woodins C cof)
  exact ⟨F,(F.realize omega ord unb F.poset).2⟩

#print axioms with_real_object
#print axioms facts
#print axioms realize
end TwinGround
end UltimateL.Intro.WeakCollapse.Steel66
