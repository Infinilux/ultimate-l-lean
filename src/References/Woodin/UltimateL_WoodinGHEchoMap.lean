import UltimateL_WoodinGHEchoReflect

/-! Test elementarity inside HC with a pair of local evaluation rows.
The reference notion is the library map on every internal formula code. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

set_predicate GhEchoElem / ghEchoElem_m (w X Y j) in M using J, Z.1 :=
  ⟪∃ c R d S, Smem_d(c,X,R) ∧ Smem_d(d,Y,S) ∧ smap_sat_l(w,c,d,X,Y,j)⟫

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate GhEchoCheck_d / ghEchoCheck_m (w X Y j) in M using I :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(j,X,Y) ∧ ¬ GhEchoFault_d(w,X,Y,j)⟫
end

variable (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)

include hw dc hc in
theorem gh_echo_exact (xh : M.mem X H) (yh : M.mem Y H) (jh : M.mem j H)
    (sm : Smem_d J c X R) (sn : Smem_d J d Y S) :
    Smap_d J w c d X Y j ↔ M.IsSetInjectionFromTo J j X Y ∧ ¬ GhEchoFault Z H w X Y j := by
  refine ⟨fun emb => ⟨emb.1,gh_echo_no_fault Z sm sn emb⟩,?_⟩
  exact fun h => gh_echo_of_no_fault Z hw sm sn h.1 (fun _ fault => h.2
    (gh_echo_reflect Z hw dc hc ((hc _).mp xh) ((hc _).mp yh) ((hc _).mp jh) fault))

variable (real : Baire_d J w R) (ne : Nonempty {y // M.mem y H})
local_alias "L₀" => rt_model_l H ne

include dc hc real in
set_option maxHeartbeats 1800000 in
theorem gh_echo_check (v X Y j : (L₀).Domain) (eq : v.val = w)
    (wx : M.mem w X.val) (wy : M.mem w Y.val) {n} (ρ : Env L₀ n) (t u a b : Term n)
    (et : t.eval ρ = v) (eu : u.eval ρ = X) (ea : a.eval ρ = Y) (eb : b.eval ρ = j) :
    Formula.satisfies ρ (ghEchoCheck_m (𝒞:=kpair_convention_l) t u a b) ↔
      GhEchoElem Z w X.val Y.val j.val := by
  have tr := gh_hc_space_transitive hc
  have rd := gh_hc_space_closed Z dc real hc
  let I := rt_pair_l tr ne Z.1 (gh_rud_pair Z rd)
  rw [ghEchoCheck_sat_l I (rt_model_ext_l Z.1 tr ne),et,eu,ea,eb,GhEchoCheck_d,
    rt_injection_l tr ne Z.1 (KP.exists_pair K) (gh_rud_pair Z rd),
    gh_echo_fault_read Z tr ne rd,eq]
  have law {c S d D} (sm : Smem_d J c X.val S) (sn : Smem_d J d Y.val D) :=
    gh_echo_exact Z real.1 dc hc X.property Y.property j.property sm sn
  constructor
  · intro h
    obtain ⟨c,S,sm⟩ := smdl_membership_l J Z ⟨w,wx⟩
    obtain ⟨d,D,sn⟩ := smdl_membership_l J Z ⟨w,wy⟩
    exact ⟨c,S,d,D,sm,sn,(law sm sn).mpr h⟩
  rintro ⟨c,S,d,D,sm,sn,emb⟩
  exact (law sm sn).mp emb

#print axioms gh_echo_exact
#print axioms gh_echo_check
end UltimateL.Intro.RankMarker
