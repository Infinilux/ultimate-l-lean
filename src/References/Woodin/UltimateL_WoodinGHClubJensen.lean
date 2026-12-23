import UltimateL_WoodinGHClubImage

/-! Lift the bounded certificates through union with the parameter and the
full relative Jensen recursion, uniformly over every seed of an earlier layer. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

theorem gh_club_ja_core (ρ : Env M 1)
    (h : Si_cert_d C jh_op_s ⟨Fin.elim0,ρ.free⟩ F Y) :
    Si_cert_d C ja_core_s ρ F Y := by
  obtain ⟨D,dc,td,yd,m⟩ := h
  refine ⟨D,dc,td,yd,?_⟩
  have hiff : ja_core_s.matrix.toUnarySchema.denote ((ρ.push F).push Y) D ↔
      jh_op_s.matrix.toUnarySchema.denote
        (((⟨Fin.elim0,ρ.free⟩ : Env M 0).push F).push Y) D := by
    simp only [schema_read, ja_core_s, S1_binary.matrix_sat_l]
    apply Iff.of_eq
    apply congrArg (Definitional.ClosedFormula.denote (M := M) jh_op_s.matrix.code)
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  exact hiff.mpr m

include Z in
theorem gh_club_ja_join (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (bc : M.mem B C) (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (ub : M.mem T B)
    (h : Si_cert_d B ja_core_s (ja_env_l T) F X) :
    ∃ Y, Si_cert_d C ja_op_s (ja_env_l T) F Y := by
  obtain ⟨D,db,_,xd⟩ := h.enclosed_l
  obtain ⟨Y,yb,un⟩ := rb.union_l K ub (tb D db X xd)
  have join : Si_cert_d C ja_join_s (ja_env_l T) X Y :=
    si_delta_l _ (ja_env_l T) ⟨B,bc,tb,yb⟩
      ((S1_binary.of_delta0_sat_l _ (ja_env_l T) X Y).mp ((ja_join_sat_l _ X Y).mpr un))
  exact ⟨Y,si_comp_l K rc (gh_club_cert_mono (tc B bc) h) join⟩

variable (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (tr : M.TransitiveSet S)

include hw wk reg tr in
set_option maxHeartbeats 1000000 in
theorem gh_club_ja_spreads : GhClubSpreads ja_op_s S κ := by
  intro b bk B jb
  obtain ⟨d,dk,bd,_,D,jd,td,rd,_⟩ := gh_club_larger Z hw wk reg tr bk bk
  obtain ⟨l,lk,L,jl,all⟩ := gh_club_step_spreads Z hw wk reg tr dk jd
  obtain ⟨e,ek,de,le,E,je,te,_,_⟩ := gh_club_larger Z hw wk reg tr dk lk
  obtain ⟨c,ck,ec,_,C,jc,tc,rc,_⟩ := gh_club_larger Z hw wk reg tr ek ek
  obtain ⟨u,uk,cu,_,U,ju,tu,ru,_⟩ := gh_club_larger Z hw wk reg tr ck ck
  have ok := reg.isCardinal.1
  have sub := ja_mono_l S P₀ ((ok.mem dk).transitive b bd) jb jd
  have lift := ja_mono_l S P₀ ((ok.mem ek).transitive l le) jl je
  have mid := ja_mono_l S P₀ ((ok.mem ek).transitive d de) jd je
  have eC := ja_mem_l S P₀ ec je jc
  refine ⟨u,uk,U,ju,fun T tB F fB => ?_⟩
  let ρ : Env M 0 := ⟨Fin.elim0,(ja_env_l T).free⟩
  obtain ⟨Y,h⟩ := gh_club_jh_op Z tc rc eC te mid td rd (sub F fB) ρ
    (fun x xd => (all ρ x xd).imp fun _ => gh_club_cert_mono lift)
  exact gh_club_ja_join Z tu ru (ja_mem_l S P₀ cu jc ju) tc rc
    (tc E eC T (mid T (sub T tB))) (gh_club_ja_core (ja_env_l T) h)

include hw wk reg tr in
theorem gh_club_ja_certificates (ak : M.mem a κ) (bk : M.mem b κ) (jb : Relative.Ja_value_d S b B) :
    GhClubGood (rc_value_s ja_op_s) S κ B a :=
  gh_club_recursion Z ja_op_s (fun T => ja_op_unique_l P₀ (ja_env_l T))
    hw wk reg tr (gh_club_ja_spreads Z hw wk reg tr) ak bk jb

#print axioms gh_club_ja_core
#print axioms gh_club_ja_join
#print axioms gh_club_ja_spreads
#print axioms gh_club_ja_certificates
end UltimateL.Intro.RankMarker
