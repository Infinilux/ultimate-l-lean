import UltimateL_WoodinIssue30ShiftRead
/-!
# The exact two-step clause, including order size ≤ δ in the second step

The query may be new at the first step. We first move a finite layer,
then query the very same layer at the new real, and move that bit across
the second prescribed generic.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric
variable {w κ α Ω A P R K Q S B V X T b : M.Domain}
  {g : M.Domain → Prop}
local_alias "L" => extension_l M Z X T X g
variable {μ δ : M.Domain}
open Window
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Ω) (wl : M.mem w Ω)
  (cof : Unbounded C Ω) (high : Levy Z w Ω K Q S)
  (ψ : Rt_form_m 4) (l : List Request) (a : Packet M)
  (works : ∀ A : Diagram, Admits A l → Input ψ A → FiniteShell.Output ψ A)
  (start : Signal C w Ω Q S ψ l a)
  (count : ∃ e : Nat → M.Domain, Function.Surjective e)

def args5 (a : Packet M) := issue30Args a.p a.tree a.x a.f a.g

theorem shuffle {N : Structure.{0}} (r : M.Domain → N.Domain) :
    image_env_l r (args5 a) = args5 (a.map r) := by
  unfold image_env_l args5 issue30Args
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))),rfl⟩

theorem denote_read (z : M.Models ZF) :
    (issue30VirtualReadSchema ψ).denote (args5 a) a.y ↔ a.read z ψ :=
  issue30Read_denote z (issue30PointedSchema (issue30FiniteSchema ψ))
    (issue30PositionSchema issue30VirtualSchema (issue30AddressSchema (issue30FiniteSchema ψ)))
    a.p a.tree a.x a.f a.g a.y

theorem full_check (O : Cond_order_d M X T X) (gen : Generic_d M X T X g)
    (u : M.Domain → L.Domain) (ug : ∀ a, Gval_d M X T X g a (u a)) :
    Function.Injective u ∧ ∀ a y, L.mem y (u a) ↔ ∃ x, M.mem x a ∧ u x = y := by
  obtain ⟨d,e⟩ := check_embedding Z O gen
  rw [← show d.map = u from funext fun a => (e a).unique_l O Z gen (ug a)]
  exact ⟨d.inj,d.full⟩

include hw lim wl cof high works start count in
set_option maxHeartbeats 380000 in
theorem two_step (dΩ : M.mem δ Ω) :
    Issue30TwoStep C (issue30VirtualReadSchema ψ) (args5 a) w δ := by
  intro P V small OP G gen F zF u ug A R size₂ OA H gen' v vg y fy
  obtain ⟨μ,md,size⟩ := small
  have mo := lim.1.transitive δ dΩ μ md
  have hu := full_check C OP gen u ug
  let i : FullMap M F := ⟨u,hu.1,hu.2⟩
  let D := preserves_zfc_l OP C gen
  have hv := full_check D OA gen' v vg
  let j : FullMap F (extension_l F zF A R A H) := ⟨v,hv.1,hv.2⟩
  have nw := image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP zF) hw
  have nl := (image_limit_kp_iff_l i.map i.inj i.full k (ZF.modelsKP zF)).mp lim
  have nc := survives_limit C OP gen i ug hw lim.1 cof mo size
  have nh := levy_image Z zF i hw high
  have init := retain C OP gen i ug hw lim cof mo size count high ψ l a start
  let a' := {a.map i.map with y := y}
  have ysig : Signal D (i.map w) (i.map Ω) (i.map Q) (i.map S) ψ l a' :=
    retarget D ψ (a.map i.map) l init
  obtain ⟨enu,onto⟩ := count
  obtain ⟨u',onto'⟩ := extension_countable_l Z (B:=P) (R:=V) (z:=P) (G:=G) enu onto
  have stable := unchanged D OA gen' j vg nw nl (i.mem.mpr wl) nc (i.mem.mpr dΩ)
    size₂ ⟨u',onto'⟩ nh ψ l a' works ysig fy
  rw [shuffle a u,shuffle (a.map u) v]
  exact (denote_read ψ a' zF).trans (stable.trans
    (denote_read ψ (a'.map j.map) (preserves_zf_l OA zF gen')).symm)

include hw lim wl cof high works start count in
theorem stable_countable (dΩ : M.mem δ Ω) :
    Formula.satisfies (((args5 a).push w).push δ) (issue30Stable_m (issue30VirtualReadSchema ψ)) :=
  (issue30Stable_sat_l C (issue30VirtualReadSchema ψ) (args5 a) w δ count).mpr (two_step C hw lim wl cof high ψ l a works start count dΩ)

#print axioms two_step
#print axioms stable_countable
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
