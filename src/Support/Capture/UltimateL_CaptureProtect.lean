import UltimateL_CaptureElevate
import UltimateL_SeedDescentNames

/-!
# Preserve the same certificate of failure through elementary extension

No generic filter on the original model is carried into the extension.
The same ground condition, comparison table and forced bad names are
transferred together. The contradiction need only apply at the images
of the original parameters, not at arbitrary cardinals.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro
open UltimateL.CollapseTrace UltimateL.Seed
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (CM : M.Models ZFC) (CN : N.Models ZFC)
local_alias "ZM" => ZFC.models_zf_l CM
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "IM" => kp_pair_l (ZF.modelsKP ZM)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)

variable (j : M.Domain → N.Domain) (pe : Pe_d (M := M) (N := N) j)
    {k : Kind} {ω δ V P R κ X f Y Q T b p w z : M.Domain}
include pe CM CN

theorem elevate_chart {t : Fin 10 → M.Domain}
    (a : ForcedChart M P R z p b X T f t) :
    ForcedChart N (j P) (j R) (j z) (j p) (j b) (j X) (j T) (j f) (fun i => j (t i)) :=
  ⟨(elementary_mem pe).mpr a.base, (elementary_edge ZM ZN j pe).mp a.below,
    fun i => (elementary_name ZM ZN j pe).mp (a.names i),
    (elementary_check ZM ZN j pe).mp a.rank, (elementary_gname ZM ZN j pe).mp a.generic,
    (elementary_check ZM ZN j pe).mp a.table, (elementary_check ZM ZN j pe).mp a.graph,
    (elementary_force j pe chartCode chartCode_closed (chartEnv M t)).mp a.force⟩

theorem elevate_descent {t : Fin 4 → M.Domain}
    (a : ForcedDescent M P R p b X T t) :
    ForcedDescent N (j P) (j R) (j p) (j b) (j X) (j T) (fun i => j (t i)) :=
  ⟨(elementary_mem pe).mpr a.base, (elementary_edge ZM ZN j pe).mp a.below,
    fun i => (elementary_name ZM ZN j pe).mp (a.names i),
    (elementary_check ZM ZN j pe).mp a.rank, (elementary_gname ZM ZN j pe).mp a.generic,
    (elementary_check ZM ZN j pe).mp a.table,
    (elementary_force j pe descentCode descent_closed (descentEnv M t)).mp a.force⟩

theorem protect_descent {t : Fin 4 → M.Domain}
    (sc : SupercompactAt IM δ) (tower : Tower IM k ω δ V P R) (hp : M.mem p P)
    (table : Fe_table_d false X P X Y Q T)
    (forced : ForcedDescent M P R p b X T t)
    (block : SupercompactAt IN (j δ) → Tower IN k (j ω) (j δ) (j V) (j P) (j R) →
      N.mem (j p) (j P) → Fe_table_d false (j X) (j P) (j X) (j Y) (j Q) (j T) →
      ForcedDescent N (j P) (j R) (j p) (j b) (j X) (j T) (fun i => j (t i)) → False) : False :=
  block (elevate_sc CM CN j pe sc) (elevate_tower CM CN j pe tower)
    ((mem_iff pe _ _).mp hp) (elevate_table CM CN j pe table) (elevate_descent CM CN j pe forced)

theorem protect_chart {φ : Matrix} {t : Fin 10 → M.Domain}
    (sc : SupercompactAt IM δ) (tower : Tower IM k ω δ V P R)
    (hp : M.mem p P) (tr : M.TransitiveSet X)
    (closed : ∀ a r, M.mem a P → Fn0_d a X r → M.mem r X)
    (table : Fe_table_d false X P X Y Q T)
    (box : ∀ s y, Rd_entry_d (M:=M) s y f → MatrixDirectedBox CM φ κ y)
    (level : (k = .full → κ = δ ∨ M.IsCardinalSuccessor IM κ ω) ∧
      (k = .countable → M.IsCardinalSuccessor IM κ ω))
    (forced : ForcedChart M P R P p b X T f t) (nw : Name_d M P w)
    (rej : Rejects M P R P p φ (t 9) w)
    (block : SupercompactAt IN (j δ) → Tower IN k (j ω) (j δ) (j V) (j P) (j R) →
      N.mem (j p) (j P) → N.TransitiveSet (j X) →
      (∀ a r, N.mem a (j P) → Fn0_d a (j X) r → N.mem r (j X)) →
      Fe_table_d false (j X) (j P) (j X) (j Y) (j Q) (j T) →
      (∀ s y, Rd_entry_d (M:=N) s y (j f) → MatrixDirectedBox CN φ (j κ) y) →
      ((k = .full → j κ = j δ ∨ N.IsCardinalSuccessor IN (j κ) (j ω)) ∧
        (k = .countable → N.IsCardinalSuccessor IN (j κ) (j ω))) →
      ForcedChart N (j P) (j R) (j P) (j p) (j b) (j X) (j T) (j f) (fun i => j (t i)) →
      Name_d N (j P) (j w) → Rejects N (j P) (j R) (j P) (j p) φ (j (t 9)) (j w) → False) :
    False := by
  let ρ : Env M 1 := ⟨fun _ => X,fun _ => X⟩
  have tr' := (transitive_sat_l (image_env_l j ρ) .newest).mp
    ((pe _ (transitive_m_freeClosed .newest rfl) ρ).mp ((transitive_sat_l ρ .newest).mpr tr))
  exact block (elevate_sc CM CN j pe sc) (elevate_tower CM CN j pe tower)
    ((mem_iff pe _ _).mp hp) tr' (elevate_graphs CM CN j pe closed)
    (elevate_table CM CN j pe table) (elevate_box CM CN j pe box)
    (elevate_level CM CN j pe level) (elevate_chart CM CN j pe forced)
    ((elementary_name ZM ZN j pe).mp nw) (elevate_reject j pe rej)

end UltimateL.CoveringInternal
