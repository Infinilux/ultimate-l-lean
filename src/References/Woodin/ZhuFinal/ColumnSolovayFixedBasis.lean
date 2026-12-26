import ColumnSolovayGraphBuild
import ColumnSolovayChartChoice
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1800000 in
/-- Fixed-instance Solovay basis inside the genuine L(R) model, without
a scale theorem. The one additional real parameter is selected along
with the first true good Jensen level. -/
theorem fixed_basis {w R θ e S x f g E : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (empty : ∀ a,¬M.mem a e)
    (seed : Seed (M:=M) e R S) (all : ∀ y,La_d S y)
    (od : Od_d x) (xr : M.mem x R)
    (ψ : Rt_form_m 3) (sub : M.MemberSubset E R)
    (hit : Rt_truth_d E R ψ (fun i=>[x,f,g].get i)) :
    ∃ p Y, M.mem p R ∧ M.MemberSubset Y R ∧ Rt_truth_d Y R ψ (fun i=>[x,f,g].get i) ∧
      ∀ sign : Bool, GhSigmaAt (M:=M) R (fun i : Fin 4=>[x,f,g,p].get i)
        (fun z=>if sign then M.mem z Y else ¬M.mem z Y) := by
  have es : M.MemberSubset e R := fun a h=>(empty a h).elim
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨p,a,T,F,pr,_,lev,tr,fn,onto,local',earlier⟩ :=
    least_good_layer Z real th es seed all od xr fr gr ψ sub hit
  let ρ0 := env e R x f g p S
  have vs := params_inside seed xr fr gr pr
  obtain ⟨st,ready,goodHere⟩ := (local_read Z ψ ρ0 tr vs).mp local'
  let ne : Nonempty {z // M.mem z T} := ⟨⟨S,st⟩⟩
  let N := rt_model_l T ne
  let ρ : Env N 6 := ⟨fun i=>⟨ρ0.bound i,tr S st _ (vs i)⟩,fun _=>⟨S,st⟩⟩
  have params : ∀ i,(ρ.bound i).val=ρ0.bound i := fun _=>rfl
  have allR := all_reals_of_seed tr st seed
  have root : GhNativeRootDecoder (M:=M) T x decode :=
    ⟨allR x xr,(root_read ρ).mp ((good_read ψ ρ).mp goodHere).1⟩
  obtain ⟨q,Y,row,selected⟩ := selected_sign Z tr ne ψ ρ goodHere
  have test := chosen_global_read Z tr ne ψ ρ q Y row
  have eq : (fun i : Fin 3=>(ρ.bound ⟨i.val+2,by omega⟩).val)=fun i=>[x,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  have pass : Rt_truth_d Y.val R ψ (fun i=>[x,f,g].get i) := eq ▸ test.2
  obtain ⟨D,dr,graph⟩ := graph_with_extra Z real dc idx xr tr allR fn onto es seed st ready root
  have minimal : MinimalGood ψ S T ρ0 := ⟨a,lev,local',earlier⟩
  refine ⟨p,Y.val,pr,test.1,pass,fun sign => ⟨chartMatrix ψ sign,fun z zr => ?_⟩⟩
  have envEq : (Fin.cases z (fun i : Fin 4=>[x,f,g,p].get i))=fun i=>[z,x,f,g,p].get i :=
    funext (Fin.cases rfl (fun _=>rfl))
  constructor
  · intro hz
    have sgn := (selected ⟨z,allR z zr⟩ sign).mpr hz
    have yes := build_extra Z real empty seed tr allR lev st ready ψ sign ρ params earlier goodHere zr sgn
    exact ⟨D,dr,envEq.symm ▸ graph p z pr zr ψ sign yes⟩
  · rintro ⟨D',d'r,hD⟩
    have hD' : Rt_truth_d D' R (chartMatrix ψ sign) (fun i=>[z,x,f,g,p].get i) := envEq ▸ hD
    obtain ⟨T',choice⟩ := matrix_choice Z real dc idx empty seed xr pr zr ψ sign d'r hD'
    exact carrier_sign Z ψ sign minimal ne ρ params selected choice

#print axioms fixed_basis
end EmptyBasis
end UltimateL.Intro.RankMarker
