import ColumnZhuArithmeticHC
import ColumnPresentedNameTest
import LowSecondName
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteUniform
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

variable {w R θ z f g:M.Domain}
variable (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)(th:Theta J R θ)
variable (ze:∀t,¬M.mem t z)(zw:M.mem z w)(idx:Kc_index_d J w f g)

include real ad dc th in
theorem zhu_pc_fin_all {n:Nat}{P:Fin n→M.Domain→Prop}(p:∀i,GhPointclass Z w R θ (P i)):
    GhPointclass Z w R θ (fun x=>∀i,P i x):=by
  induction n with
  | zero =>
    apply gh_pc_congr Z (gh_pc_unconditional_top Z real ad dc th)
    exact fun x _=>⟨fun _ i=>i.elim0,fun _=>True.intro⟩
  | succ n ih =>
    apply gh_pc_congr Z (gh_pc_and Z real ad dc th (p 0) (ih (fun i=>p i.succ)))
    exact fun x _=>⟨fun h=>Fin.cases h.1 h.2,fun h=>⟨h 0,fun i=>h i.succ⟩⟩

include real ad dc th ze zw idx in
/-- Pure HC test on literal raw name parameters, compiled through the old
finite real formula machinery. Only this fixed arithmetic test uses it. -/
theorem zhu_pure_named_pc {n:Nat}(φ:Kh_form_m n):
    VpNameTest Z w R θ (fun b:Fin n→M.Domain=>
      ∃a:Fin n→M.Domain,(∀i,Kh_name_d w z f g (b i) (a i))∧Kh_truth_d z (Kh_counted_d w) φ a):=by
  let lift (a:Fin n→M.Domain) (f g:M.Domain):Fin (n+2)→M.Domain:=
    Fin.addCases a (fun i=>[f,g].get i)
  let fp:Fin (n+2):=Fin.natAdd n 0
  let gp:Fin (n+2):=Fin.natAdd n 1
  let fm:=kc_hc_compile_m φ fp gp (Fin.castAdd 2)
  let pred (a:Fin (n+2)→M.Domain):Prop:= (∀i:Fin n,Rt_truth_d z R kc_valid_t
    (fun j=>[a fp,a gp,a (Fin.castAdd 2 i)].get j))∧Rt_truth_d z R fm a
  have all:VpNameTest Z w R θ pred:=by
    intro a names
    apply gh_pc_and Z real ad dc th
    · apply zhu_pc_fin_all Z real ad dc th
      intro i
      exact gh_projective_pointclass Z real ad dc th ze kc_valid_t
        (fun x j=>[a x fp,a x gp,a x (Fin.castAdd 2 i)].get j)
        (Fin.cases (names fp) (Fin.cases (names gp) (Fin.cases (names (Fin.castAdd 2 i)) (fun j=>j.elim0))))
    · exact gh_projective_pointclass Z real ad dc th ze fm a names
  have fr: M.mem f R:=(real.2 f).mpr (fn0_function_l K idx.fst)
  have gr: M.mem g R:=(real.2 g).mpr (fn0_function_l K idx.snd)
  -- Place the two real constants first for the actual pinning operation.
  let perm (i:Fin (n+2)):Fin (n+2):=
    Fin.addCases (fun j:Fin n=>⟨j.val+2,by omega⟩) (fun j:Fin 2=>⟨j.val,by omega⟩) i
  have renamed:VpNameTest Z w R θ (fun a:Fin (n+2)→M.Domain=>pred (a∘perm)):=vp_name_rename Z perm all
  have fpin:=vp_name_pin Z real ad dc th f fr renamed
  have gpin:=vp_name_pin Z real ad dc th g gr fpin
  have eq (a:Fin n→M.Domain):((Fin.cases f (Fin.cases g a))∘perm)=lift a f g:=by
    funext i
    refine Fin.addCases (motive:=fun i=>((Fin.cases f (Fin.cases g a))∘perm) i=lift a f g i) ?_ ?_ i
    · intro j
      have ep:perm (Fin.castAdd 2 j)=j.succ.succ:=by
        unfold perm; rw [Fin.addCases_left]; exact Fin.ext rfl
      simp only [Function.comp_apply,ep,Fin.cases_succ]
      unfold lift; rw [Fin.addCases_left]
    · intro j
      have ep:perm (Fin.natAdd n j)=⟨j.val,by omega⟩:=by
        unfold perm; rw [Fin.addCases_right]
      simp only [Function.comp_apply,ep]
      unfold lift
      rw [Fin.addCases_right]
      refine Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>t.elim0) k) j
  refine vp_name_congr Z real gpin (fun b br=>?_ )
  change pred (((Fin.cases f (Fin.cases g b))∘perm))↔_
  rw [eq]
  have left i:lift b f g (Fin.castAdd 2 i)=b i:=Fin.addCases_left i
  have lfp:lift b f g fp=f:=by unfold lift fp; rw [Fin.addCases_right]; rfl
  have lgp:lift b f g gp=g:=by unfold lift gp; rw [Fin.addCases_right]; rfl
  have re x:M.mem x R↔Fn0_d w w x:=(real.2 x).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have body (a:Fin n→M.Domain)(an:∀i,Kh_name_d w z f g (b i) (a i)):
      Rt_truth_d z R fm (lift b f g)↔Kh_truth_d z (Kh_counted_d w) φ a:=by
    unfold fm
    apply kc_hc_compile_truth_l Z real.1 dc ze zw re (fun x xz=>(ze x xz).elim)
    · rw [lfp,lgp]; exact idx
    · intro i; rw [lfp,lgp,left]; exact an i
  constructor
  · rintro ⟨va,h⟩
    have all i:∃t,Kh_name_d w z f g (b i) t:=by
      obtain ⟨t,_,nt⟩:=kc_valid_name_l Z real.1 dc ze zw re idx (br i) (by
        have hv:=va i; rw [lfp,lgp,left] at hv; exact hv)
      exact ⟨t,nt⟩
    let a:Fin n→M.Domain:=fun i=>Classical.choose (all i)
    have an:∀i,Kh_name_d w z f g (b i) (a i):=fun i=>Classical.choose_spec (all i)
    exact ⟨a,an,(body a an).mp h⟩
  · rintro ⟨a,an,h⟩
    exact ⟨fun i=>by rw [lfp,lgp,left]; exact named_valid Z real ze zw idx (br i) (an i),
      (body a an).mpr h⟩

include real ad dc th ze zw idx in
theorem zhu_real_named_pc:
    VpNameTest Z w R θ (fun a:Fin 2→M.Domain=>Kh_name_d w z f g (a 0) (a 1)):=by
  let pred (a:Fin 4→M.Domain):Prop:=
    Rt_truth_d z R kc_valid_t (fun i=>[a 0,a 1,a 2].get i)∧Rt_truth_d z R gh_real_hc_root_t a
  have point:VpNameTest Z w R θ pred:=by
    intro a names
    exact gh_pc_and Z real ad dc th
      (gh_projective_pointclass Z real ad dc th ze kc_valid_t (fun x i=>[a x 0,a x 1,a x 2].get i)
        (Fin.cases (names 0) (Fin.cases (names 1) (Fin.cases (names 2) (fun i=>i.elim0)))))
      (gh_projective_pointclass Z real ad dc th ze gh_real_hc_root_t a names)
  have fr: M.mem f R:=(real.2 f).mpr (fn0_function_l K idx.fst)
  have gr: M.mem g R:=(real.2 g).mpr (fn0_function_l K idx.snd)
  refine vp_name_congr Z real (vp_name_pin Z real ad dc th g gr (vp_name_pin Z real ad dc th f fr point)) ?_
  intro a ar
  have env:(Fin.cases f (Fin.cases g a))=(fun i:Fin 4=>[f,g,a 0,a 1].get i):=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0)))))
  unfold pred
  rw [env]
  change (Rt_truth_d z R kc_valid_t (fun i=>[f,g,a 0].get i)∧
    Rt_truth_d z R gh_real_hc_root_t (fun i=>[f,g,a 0,a 1].get i))↔_
  have re x:M.mem x R↔Fn0_d w w x:=(real.2 x).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨u,_,nu⟩:=kc_valid_name_l Z real.1 dc ze zw re idx (ar 0) v
    exact ((gh_real_hc_root_truth Z real idx ze zw (ar 1) nu).mp h) ▸ nu
  · intro h
    exact ⟨named_valid Z real ze zw idx (ar 0) h,(gh_real_hc_root_truth Z real idx ze zw (ar 1) h).mpr rfl⟩

#print axioms zhu_pure_named_pc
#print axioms zhu_real_named_pc
end UltimateL.RouteCol
