import UltimateL_WoodinIssue30JoinedTrace
/-!
# An elementary simultaneous realization, for every original ground

This is an auxiliary elementary extension for transferring fixed
statements. It does not produce an ultrapower or tower generic for M
inside M, or add an inaccessible above the packed parameters.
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
variable {C} (U : Ultra Index) (s : ∀ i : Index, Sample C w Λ pack i)
local_alias "W" => fun i => (s i).W
local_alias "K" => fun i => (s i).K
local_alias "N" => Constant M
local_alias "W'" => U.product W
local_alias "K'" => U.product K
local_alias "N'" => U.product N
local_alias "u" => U.productFull (fun i => (s i).u)
local_alias "v" => U.productFull (fun i => (s i).v)
local_alias "π" => U.liftMap (fun i => (s i).π)
local_alias "σ" => U.liftMap (fun i => (s i).σ)
local_alias "j" => U.liftMap (fun i => (s i).j)
local_alias "n₀" => U.give W (fun i => (s i).n)
local_alias "l₀" => U.give W (fun i => (s i).l)
local_alias "Q₀" => U.give K (fun i => (s i).Q)
local_alias "H₀" => U.give N (fun i => (s i).H)
local_alias "P₀" => U.give W (fun i => (s i).P)
local_alias "R₀" => U.give W (fun i => (s i).R)
local_alias "G₀" => fun p => N'.mem (u.map p) H₀

/-- μ is the comparison with the *original* ground. π and σ are
uncollapse maps into the same elementary extension N. The inclusions
u and v into N are different from these two elementary maps. -/
structure TwinGround (M : Structure.{0}) (w Λ pack : M.Domain) where
  N : Structure.{0}
  W : Structure.{0}
  K : Structure.{0}
  cn : N.Models ZFC
  cw : W.Models ZFC
  ck : K.Models ZFC
  μ : M.Domain → N.Domain
  π : W.Domain → N.Domain
  σ : K.Domain → N.Domain
  j : W.Domain → K.Domain
  diag : Elementary μ
  ground : Elementary π
  factor : Elementary σ
  triangle : ∀ z, σ (j z) = π z
  u : FullMap W N
  v : FullMap K N
  n : W.Domain
  l : W.Domain
  x : W.Domain
  omega : π n = μ w
  height : π l = μ Λ
  packed : π x = μ pack
  X : N.Domain
  range : HasRange u X
  J : N.Domain
  fn : N.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l cn))) J
  graph : ∀ a, Entry_d N (u.map a) (v.map (j a)) J
  A : W.Domain
  P : W.Domain
  R : W.Domain
  H : N.Domain
  poset : Levy (ZFC.models_zf_l cw) n l A P R
  sub : N.MemberSubset H (u.map P)
  generic : Generic_d W P R P (fun p => N.mem (u.map p) H)
  Q : K.Domain
  actual : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ck))) (j n) Q
  agreed : ∀ z, N.mem z (v.map Q) ↔ Fn0_d (M:=N) (u.map n) (u.map n) z ∧
    OldRead u (ZF.modelsKP (ZFC.models_zf_l cw)) (fun p => N.mem (u.map p) H) n l z

namespace TwinGround
variable {M : Structure.{0}} {w Λ pack : M.Domain} (F : TwinGround M w Λ pack)

theorem elem : Elementary F.j := triangle_el F.ground F.factor F.triangle

def genericFilter (p : F.W.Domain) := F.N.mem (F.u.map p) F.H

end TwinGround

include C s in
theorem join_samples (fine : ∀ q, U.large (fun i => q ∈ i)) :
    Nonempty (TwinGround M w Λ pack) := by
  have cn := ambient C U
  have ground : Elementary π := finite_to_el U fine (fun i => (s i).π) (fun i => (s i).ground)
  have factor : Elementary σ := finite_to_el U fine (fun i => (s i).σ) (fun i => (s i).factor)
  have cw := downward (U.product_ext W (fun i => (s i).kw.1)) cn ground
  have ck := downward (U.product_ext K (fun i => (s i).kk.1)) cn factor
  have kw := ZF.modelsKP (ZFC.models_zf_l cw)
  let A := U.give W (fun i => (s i).A)
  have std : Standard kw n₀ l₀ A P₀ R₀ :=
    (U.row_standard W (fun i => (s i).kw) kw _ _ _ _ _).mpr (U.all fun i => (s i).poset)
  have real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ck))) (j n₀) Q₀ :=
    (actual_sat_l (ZFC.models_zf_l ck) _).mp (joined_actual U s)
  exact ⟨⟨N',W',K',cn,cw,ck,diagonal U M,π,σ,j,diagonal_el U M,ground,factor,
    joined_triangle U s,u,v,n₀,l₀,U.give W (fun i => (s i).x),
    (U.give_eq N).mpr (U.all fun i => (s i).omega),
    (U.give_eq N).mpr (U.all fun i => (s i).height),
    (U.give_eq N).mpr (U.all fun i => (s i).packed),
    U.give N (fun i => (s i).X),U.row_range W N (fun i => (s i).u)
      (fun i => (s i).X) (fun i => (s i).range),
    U.give N (fun i => (s i).J),joined_function U s,joined_graph U s,
    A,P₀,R₀,H₀,(as_standard _).mp std,joined_sub U s,joined_gen U s,Q₀,real,
    joined_match U s kw⟩⟩

theorem match_exists (C : M.Models ZFC) (hw : M.IsOmega w)
    (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
    (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (cof : Unbounded C Λ) (ψ : Rt_form_m 4) (pack : M.Domain) :
    Nonempty (TwinGround M w Λ pack) := by
  obtain ⟨U,fine⟩ := fine_lists Lr_formula
  exact join_samples (C:=C) U
    (fun i => Classical.choice (samples_exist C hw lim wl rank cond cof ψ pack i)) fine

theorem twin_ground (C : M.Models ZFC) (hw : M.IsOmega w)
    (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ) (cof : Unbounded C Λ)
    (ψ : Rt_form_m 4) (pack : M.Domain) : Nonempty (TwinGround M w Λ pack) := by
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z lim.1
  obtain ⟨b,cond,_⟩ := ct_countable_power_l I C hw lim rank (ZF.v_ordinal_mem_l I Z rank wl)
  exact match_exists C hw lim wl rank cond cof ψ pack

#print axioms twin_ground
end UltimateL.Intro.WeakCollapse.Steel66
