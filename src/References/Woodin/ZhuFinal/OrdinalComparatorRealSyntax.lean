import OrdinalComparatorParamPC
import LowSecondName
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1700000
attribute [local irreducible] kc_valid_t gh_real_hc_root_t

theorem actual_hc_name_exists {w R z f g x:M.Domain}
    (real:Baire_d J w R) (zw:M.mem z w) (idx:Kc_index_d J w f g) (xc:Kh_counted_d w x):
    ∃ p,M.mem p R∧Kh_name_d w z f g p x := by
  obtain ⟨T,h,cover⟩:=xc
  obtain ⟨p,D,F,binary,iso⟩:=kc_object_encode_l Z real.1 zw idx cover
  exact ⟨p,(real.2 p).mpr (fn0_function_l K binary.1),D,T,F,iso⟩

/-- Fixed original comparison and code parameters at slots 2..13;
the two variable actual reals have their literal HC roots pinned. -/
noncomputable def comparatorPin (c p:Fin 16) : Rt_form_m 16 :=
 .conj (kc_rt_rename_m kc_valid_t (fun i=>[4,5,c].get i))
       (kc_rt_rename_m gh_real_hc_root_t (fun i=>[4,5,c,p].get i))

noncomputable def comparatorReal (φ:Kh_form_m 12) : Rt_form_m 14 :=
  .existsR (.existsR (.conj (comparatorPin 1 2) (.conj (comparatorPin 0 3)
    (kc_hc_compile_m φ 4 5 (fun i=>[6,7,8,9,10,11,12,13,14,15,1,0].get i)))))

theorem comparatorPin_read {w R z f g A:M.Domain}
    (real:Baire_d J w R) (dc:Dc_d J w) (ze:∀ x,¬M.mem x z) (zw:M.mem z w)
    (idx:Kc_index_d J w f g) (v:Fin 16→M.Domain) (vf:v 4=f) (vg:v 5=g)
    (c p:Fin 16) (cr:M.mem (v c) R) (pr:M.mem (v p) R) (_sub:M.MemberSubset A R) :
    Rt_truth_d A R (comparatorPin c p) v ↔ Kh_name_d w z f g (v c) (v p) := by
  have valid : Rt_truth_d A R (kc_rt_rename_m kc_valid_t (fun i=>[4,5,c].get i)) v↔
      Rt_truth_d z R kc_valid_t (fun i=>[f,g,v c].get i) := by
    refine (kc_rt_rename_truth_l ..).trans ?_
    have eq:v∘(fun i:Fin 3=>[4,5,c].get i)=(fun i:Fin 3=>[f,g,v c].get i):=
      funext (Fin.cases vf (Fin.cases vg (Fin.cases rfl (fun i=>i.elim0))))
    rw [eq]
    exact uniform_unread_truth kc_valid_t uniform_guard_codes_unread.1 A z R _
  have pinned x (nm:Kh_name_d w z f g (v c) x) :
      Rt_truth_d A R (kc_rt_rename_m gh_real_hc_root_t (fun i=>[4,5,c,p].get i)) v↔x=v p := by
    refine (kc_rt_rename_truth_l ..).trans ?_
    have eq:v∘(fun i:Fin 4=>[4,5,c,p].get i)=(fun i:Fin 4=>[f,g,v c,v p].get i):=
      funext (Fin.cases vf (Fin.cases vg (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
    rw [eq]
    exact (uniform_unread_truth gh_real_hc_root_t uniform_guard_codes_unread.2.1 A z R _).trans
      (gh_real_hc_root_truth Z real idx ze zw pr nm)
  change (_∧_)↔_
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨x,_,nm⟩:=kc_valid_name_l Z real.1 dc ze zw
      (fun r=>(real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩) idx cr ((valid).mp b)
    exact ((pinned x nm).mp h) ▸ nm
  · intro nm
    exact ⟨valid.mpr (named_valid Z real ze zw idx cr nm),(pinned _ nm).mpr rfl⟩

attribute [local irreducible] comparatorPin

theorem comparatorReal_read {w R z f g A p q:M.Domain} (real:Baire_d J w R)
    (dc:Dc_d J w) (ze:∀ x,¬M.mem x z) (zw:M.mem z w) (idx:Kc_index_d J w f g)
    (sub:M.MemberSubset A R) (pr:M.mem p R) (qr:M.mem q R)
    (φ:Kh_form_m 12) (u:Fin 10→M.Domain) (b:Fin 10→M.Domain)
    (names:∀ i,Kh_name_d w z f g (b i) (u i)) :
    Rt_truth_d A R (comparatorReal φ) (Fin.cases p (Fin.cases q (Fin.cases f (Fin.cases g b))))↔
      Kh_truth_d A (Kh_counted_d w) φ ((fun i=>[u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,p,q].get i)) := by
  let env:Fin 14→M.Domain:=Fin.cases p (Fin.cases q (Fin.cases f (Fin.cases g b)))
  let ext a c:Fin 16→M.Domain:=Fin.cases c (Fin.cases a env)
  let t:Fin 12→Fin 16:=fun i=>[6,7,8,9,10,11,12,13,14,15,1,0].get i
  let dst:Fin 12→M.Domain:=(fun i=>[u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,p,q].get i)
  have pinL a c (ar:M.mem a R):
      Rt_truth_d A R (comparatorPin 1 2) (ext a c)↔Kh_name_d w z f g a p :=
    comparatorPin_read Z real dc ze zw idx (ext a c) rfl rfl 1 2 ar pr sub
  have pinR a c (cr:M.mem c R):
      Rt_truth_d A R (comparatorPin 0 3) (ext a c)↔Kh_name_d w z f g c q :=
    comparatorPin_read Z real dc ze zw idx (ext a c) rfl rfl 0 3 cr qr sub
  have read a c (an:Kh_name_d w z f g a p) (cn:Kh_name_d w z f g c q):
      Rt_truth_d A R (kc_hc_compile_m φ 4 5 t) (ext a c)↔Kh_truth_d A (Kh_counted_d w) φ dst := by
    have nm:∀ i,Kh_name_d w z f g ((ext a c) (t i)) (dst i) := by
      refine Fin.cases (names 0) (Fin.cases (names 1) (Fin.cases (names 2) (Fin.cases (names 3)
        (Fin.cases (names 4) (Fin.cases (names 5) (Fin.cases (names 6) (Fin.cases (names 7)
        (Fin.cases (names 8) (Fin.cases (names 9) (Fin.cases an (Fin.cases cn (fun i=>i.elim0))))))))))))
    exact kc_hc_compile_truth_l Z real.1 dc ze zw
      (fun r=>(real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩) sub φ 4 5 t (ext a c) dst idx nm
  change (∃ a,M.mem a R∧∃ c,M.mem c R∧Rt_truth_d A R (comparatorPin 1 2) (ext a c)∧
    Rt_truth_d A R (comparatorPin 0 3) (ext a c)∧Rt_truth_d A R (kc_hc_compile_m φ 4 5 t) (ext a c))↔_
  constructor
  · rintro ⟨a,ar,c,cr,al,cl,h⟩
    exact (read a c ((pinL a c ar).mp al) ((pinR a c cr).mp cl)).mp h
  · intro h
    obtain ⟨a,ar,an⟩:=counted_real_name_exists Z real zw idx pr
    obtain ⟨c,cr,cn⟩:=counted_real_name_exists Z real zw idx qr
    exact ⟨a,ar,c,cr,(pinL a c ar).mpr an,(pinR a c cr).mpr cn,(read a c an cn).mpr h⟩

#print axioms actual_hc_name_exists
#print axioms comparatorReal_read
end UltimateL.RouteUniform
