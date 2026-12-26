import UltimateL_WoodinGHEchoNative

/-! Cover a finite family by one transitive rudimentarily closed set.
Enlarging the ambient set keeps the same evaluation witnesses. -/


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

include Z in
theorem gh_echo_cover {m : Nat} (v : Fin m → M.Domain) :
    ∃ T, M.TransitiveSet T ∧ Rd_closed_d T ∧ ∀ i, M.mem (v i) T := by
  have pack {k : Nat} (u : Fin k → M.Domain) : ∃ D, ∀ i, M.mem (u i) D := by
    induction k with
    | zero =>
      obtain ⟨e,_⟩ := KP.exists_empty K
      exact ⟨e,fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨D,ins⟩ := ih (fun i => u i.succ)
      obtainₛ E,add := ⟪D ∪ {u 0}⟫
      exact ⟨E,Fin.cases ((add _).mpr (.inr rfl)) (fun i => (add _).mpr (.inl (ins i)))⟩
  obtain ⟨D,all⟩ := pack v
  obtain ⟨U,tu,du,_⟩ := ZF.tc_exists_l J Z D
  obtain ⟨V,close⟩ := rd_closure_exists_l (ZF.models_kpi_l Z) U
  obtain ⟨rd,uv,_⟩ := rd_closure_spec_l (ZF.models_kpi_l Z) close
  exact ⟨V,rd_closure_transitive_l (ZF.models_kpi_l Z) tu close,rd,
    fun i => uv _ (tu D du _ (all i))⟩

theorem gh_echo_probe_up (sub : M.MemberSubset T H) (t : GhEchoProbe Z T w X a f L) :
    GhEchoProbe Z H w X a f L := by
  obtain ⟨D,c,R,n,F,k,G,dt,ct,rt,nt,ft,kt,gt,rest⟩ := t
  exact ⟨D,c,R,n,F,k,G,sub D dt,sub c ct,sub R rt,sub n nt,sub F ft,sub k kt,sub G gt,rest⟩

theorem gh_echo_fault_up (sub : M.MemberSubset T H) (t : GhEchoFault Z T w X Y j) :
    GhEchoFault Z H w X Y j := by
  obtain ⟨a,f,g,L,P,at',ft,gt,lt,pt,l,r,rest⟩ := t
  exact ⟨a,f,g,L,P,sub a at',sub f ft,sub g gt,sub L lt,sub P pt,
    gh_echo_probe_up Z sub l,gh_echo_probe_up Z sub r,rest⟩

#print axioms gh_echo_cover
#print axioms gh_echo_probe_up
#print axioms gh_echo_fault_up
end UltimateL.Intro.RankMarker
