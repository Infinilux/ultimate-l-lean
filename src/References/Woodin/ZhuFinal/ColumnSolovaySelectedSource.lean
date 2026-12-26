import ColumnSolovayFixedBasis
import ColumnSolovayGameFormula
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def sourceFixed (S e R x f g p u : M.Domain) : Fin 8→M.Domain :=
  fun i=>[S,e,R,x,f,g,p,u].get i

structure SelectedSource (w R e S T F x f g p Y : M.Domain) (ψ : Rt_form_m 3) : Prop where
  tr : M.TransitiveSet T
  fn : M.IsSetFunctionFromTo J F R T
  onto : M.IsSetSurjectiveOnto J F R T
  inside : M.mem S T
  reals : M.MemberSubset R T
  minimum : MinimalGood ψ S T (env e R x f g p S)
  envTruth : ∃ ρ : Env (rt_model_l T ⟨⟨S,inside⟩⟩) 6,
    (∀ i,(ρ.bound i).val=(env e R x f g p S).bound i)∧
    (∀ zz : (rt_model_l T ⟨⟨S,inside⟩⟩).Domain,∀ sign : Bool,
      Formula.satisfies (append ρ zz) (signed ψ sign)↔(if sign then M.mem zz.val Y else ¬M.mem zz.val Y))∧
    (∀ u,M.mem u R→∀ sign : Bool,(if sign then M.mem u Y else ¬M.mem u Y)→
      ∃ η : Env (rt_model_l T ⟨⟨S,inside⟩⟩) 8,
        (∀ i,(η.bound i).val=sourceFixed S e R x f g p u i)∧Formula.satisfies η (extra ψ sign))

set_option maxHeartbeats 1800000 in
include Z in
theorem source_extra {w R e S T a x f g p z : M.Domain}
    (real : Baire_d J w R) (empty : ∀ u,¬M.mem u e) (seed : Seed (M:=M) e R S)
    (tr : M.TransitiveSet T) (all : M.MemberSubset R T)
    (lev : Ja_d S a T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (ψ : Rt_form_m 3) (sign : Bool)
    (ρ : Env (rt_model_l T ⟨⟨S,st⟩⟩) 6)
    (params : ∀ i,(ρ.bound i).val=(env e R x f g p S).bound i)
    (earlier : ∀ b,M.mem b a→∀ V,Relative.Ja_value_d S b V→¬Local ψ S V (env e R x f g p S))
    (goodHere : Formula.satisfies ρ (good ψ)) (zr : M.mem z R)
    (signedHere : Formula.satisfies (append ρ ⟨z,all z zr⟩) (signed ψ sign)) :
    ∃ η : Env (rt_model_l T ⟨⟨S,st⟩⟩) 8,
      (∀ i,(η.bound i).val=sourceFixed S e R x f g p z i)∧Formula.satisfies η (extra ψ sign) := by
  let ne : Nonempty {u // M.mem u T} := ⟨⟨S,st⟩⟩
  let N := rt_model_l T ne
  let s : N.Domain := ⟨S,st⟩
  let zz : N.Domain := ⟨z,all z zr⟩
  have e0 : (ρ.bound 0).val=e := params 0
  have r0 : (ρ.bound 1).val=R := params 1
  have ht := (gh_native_jensen_ready_height Z lev tr st ready).2
  have no : Formula.satisfies (levelEnv s ρ) (noEarlier ψ) :=
    (noEarlier_read Z tr ne s ready ht ψ ρ).mpr fun b bb V jv pos =>
      earlier b bb V jv ((local_congr ψ S V (image_env_l (fun y : N.Domain=>y.val) ρ)
        (env e R x f g p S) params).mp pos)
  have es : GhEmptySeed_d s (ρ.bound 0) (ρ.bound 1) :=
    (empty_seed_iff Z real tr all ne s (ρ.bound 0) (ρ.bound 1)).mpr
      ⟨r0,fun u h=>empty u (e0 ▸ h),e0.symm ▸ seed,ready⟩
  refine ⟨extraEnv s zz ρ,?_,(extra_read (rt_model_ext_l Z.1 tr ne) ψ sign s zz ρ).mpr
    ⟨es,no,goodHere,signedHere⟩⟩
  exact Fin.cases rfl (Fin.cases (params 0) (Fin.cases (params 1) (Fin.cases (params 2)
    (Fin.cases (params 3) (Fin.cases (params 4) (Fin.cases (params 5) (Fin.cases rfl (fun i=>i.elim0))))))))

set_option maxHeartbeats 2500000 in
include Z in
theorem fixed_selected_source {w R θ e S x f g E : M.Domain}
    (real : Baire_d J w R) (_dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (empty : ∀ a,¬M.mem a e)
    (seed : Seed (M:=M) e R S) (all : ∀ y,La_d S y)
    (od : Od_d x) (xr : M.mem x R)
    (ψ : Rt_form_m 3) (sub : M.MemberSubset E R)
    (hit : Rt_truth_d E R ψ (fun i=>[x,f,g].get i)) :
    ∃ p Y T F,M.mem p R∧M.MemberSubset Y R∧Rt_truth_d Y R ψ (fun i=>[x,f,g].get i)∧
      SelectedSource Z w R e S T F x f g p Y ψ := by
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
  obtain ⟨q,Y,row,selected⟩ := selected_sign Z tr ne ψ ρ goodHere
  have test := chosen_global_read Z tr ne ψ ρ q Y row
  have eq : (fun i : Fin 3=>(ρ.bound ⟨i.val+2,by omega⟩).val)=fun i=>[x,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  have pass : Rt_truth_d Y.val R ψ (fun i=>[x,f,g].get i) := eq ▸ test.2
  refine ⟨p,Y.val,T,F,pr,test.1,pass,⟨tr,fn,onto,st,allR,⟨a,lev,local',earlier⟩,ρ,params,selected,?_⟩⟩
  intro u ur sign yes
  exact source_extra Z real empty seed tr allR lev st ready ψ sign ρ params earlier goodHere ur
    ((selected ⟨u,allR u ur⟩ sign).mpr yes)

#print axioms source_extra
#print axioms fixed_selected_source
end EmptyBasis
end UltimateL.Intro.RankMarker
