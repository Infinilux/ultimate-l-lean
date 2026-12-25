import UltimateL_WoodinIssue30AcceptDense
/-! # The trivial prefix and permanent retention of every previously captured real. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing

theorem zero_generic (z : M.Models ZF) (hw : M.IsOmega w)
    {a : M.Domain} (empty : ∀ x, ¬M.mem x a) (lev : Levy z w a X P R) :
    Generic_d M P R P (fun p => M.mem p P) := by
  obtain ⟨p,hp,_⟩ := Levy.top z hw lev
  have zero (b : M.Domain) (hb : M.mem b P) (x : M.Domain) (hx : M.mem x b) : False := by
    obtain ⟨fn,_⟩ := (lev.conditions _).mp hb
    obtain ⟨i,j,ij⟩ := fn.1.1.1 x hx
    exact empty j (fn.1.2 i j ⟨x,ij,hx⟩).2
  have all (b c : M.Domain) (hb : M.mem b P) (hc : M.mem c P) : Entry_d M b c R :=
    (lev.order _ _).mpr ⟨hb,hc,fun x hx => (zero c hc x hx).elim⟩
  have nz x (hx : M.mem x P) : x ≠ P := fun e => KP.mem_irrefl_d (ZF.modelsKP z) P (e ▸ hx)
  refine ⟨fun a h => ⟨h,nz _ h⟩,⟨p,hp⟩,fun _ _ _ h _ => h,
    fun a b ha hb => ⟨p,hp,all p a hp ha,all p b hp hb⟩,?_⟩
  intro a ha D dense
  obtain ⟨b,hb,hd⟩ := dense a ⟨ha,nz a ha,all a a ha ha⟩
  exact ⟨b,hb.1,hd⟩

theorem Table.ground (K : N.Models KP) (e : FullMap N M) {g : N.Domain → Prop}
    (A : N.Domain) (live : ∃ c, g c) :
    Table e A g (e.map A) := by
  obtain ⟨c,hc⟩ := live
  obtain ⟨Q,hq⟩ := KP.exists_pair K c c
  have cq : N.mem c Q := (hq c).mpr (.inl rfl)
  obtainₛ T,prod := ⟪A ×ₖ Q⟫
  refine ⟨T,?_⟩
  intro d hd
  obtain ⟨p,dp⟩ := (kp_pair_l K).total d c
  exact iff_of_true (e.mem.mpr hd) ⟨c,hc,p,dp,(prod p).mpr ⟨d,hd,c,cq,dp⟩⟩

end UltimateL.Intro.WeakCollapse.Steel66

namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)

open UltimateL.Sealing

theorem start (hw : M.IsOmega w) (q : OnStages Φ) : ∃ a P H, s.Front a P H := by
  obtain ⟨t,_⟩ := s.above_one s.stages.top.2.1
  let n := s.levelOmega hw q t
  let z := ZFC.models_zf_l (s.level_zfc hw q t)
  let e := s.levelMap hw q t
  obtain ⟨a,empty,aw⟩ := (s.level_omega hw q t).1.1
  obtain ⟨X,P,R,lev⟩ := levy_exists z n a
  have al := (v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1).transitive _
    s.stages.top.2.1 (e.map a) (by rw [← s.level_n hw q t]; exact e.mem.mpr aw)
  have gen := zero_generic z (s.level_omega hw q t) empty lev
  have front := s.close_prefix hw q t al lev (H:=P.val) gen (fun _ h => h)
  exact ⟨e.map a,e.map P,P.val,front,t,
    Table.ground s.native D.groundMap (e.map P) (s.low_generic t).inhabited⟩

theorem keep {H H' x : M.Domain} {P : D.left.Domain}
    (cut : ∀ p, M.mem p H ↔ M.mem p P.val ∧ M.mem p H')
    (read : ReadsReal D s.native H x) : ReadsReal D s.native H' x := by
  obtain ⟨A,prod,tab⟩ := read
  exact ⟨A,prod,Table.raise s.native D.groundMap (P:=P) (fun c => (cut c.val).trans and_comm) tab⟩

end SmallFactor
#print axioms SmallFactor.start
#print axioms SmallFactor.keep
end UltimateL.Intro.WeakCollapse.Steel66
