import UBFixedPresentedRawBit
import OrdinalComparatorRealSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1900000
attribute [local irreducible] kc_valid_t gh_real_hc_root_t vpRawRowsHC

noncomputable def vpRawPin {m} (fi gi c p:Fin m) : Rt_form_m m :=
 .conj (kc_rt_rename_m kc_valid_t (fun i=>[fi,gi,c].get i))
       (kc_rt_rename_m gh_real_hc_root_t (fun i=>[fi,gi,c,p].get i))

theorem vp_raw_pin_read {w R z f g A:M.Domain}
    (real:Baire_d I w R) (dc:Dc_d I w) (ze:∀x,¬M.mem x z) (zw:M.mem z w)
    (idx:Kc_index_d I w f g) {m} (v:Fin m→M.Domain) (fi gi:Fin m) (vf:v fi=f) (vg:v gi=g)
    (c p:Fin m) (cr:M.mem (v c) R) (pr:M.mem (v p) R) :
    Rt_truth_d A R (vpRawPin fi gi c p) v↔Kh_name_d w z f g (v c) (v p) := by
  have valid:Rt_truth_d A R (kc_rt_rename_m kc_valid_t (fun i=>[fi,gi,c].get i)) v↔
      Rt_truth_d z R kc_valid_t (fun i=>[f,g,v c].get i) := by
    refine (kc_rt_rename_truth_l ..).trans ?_
    have eq:v∘(fun i:Fin 3=>[fi,gi,c].get i)=(fun i:Fin 3=>[f,g,v c].get i):=
      funext (Fin.cases vf (Fin.cases vg (Fin.cases rfl (fun i=>i.elim0))))
    rw [eq]
    exact uniform_unread_truth kc_valid_t uniform_guard_codes_unread.1 A z R _
  have pinned x (nm:Kh_name_d w z f g (v c) x):
      Rt_truth_d A R (kc_rt_rename_m gh_real_hc_root_t (fun i=>[fi,gi,c,p].get i)) v↔x=v p := by
    refine (kc_rt_rename_truth_l ..).trans ?_
    have eq:v∘(fun i:Fin 4=>[fi,gi,c,p].get i)=(fun i:Fin 4=>[f,g,v c,v p].get i):=
      funext (Fin.cases vf (Fin.cases vg (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
    rw [eq]
    exact (uniform_unread_truth gh_real_hc_root_t uniform_guard_codes_unread.2.1 A z R _).trans
      (gh_real_hc_root_truth Z real idx ze zw pr nm)
  change (_∧_)↔_
  constructor
  · rintro ⟨yes,hit⟩
    obtain ⟨x,_,nm⟩:=kc_valid_name_l Z real.1 dc ze zw
      (fun r=>(real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩) idx cr (valid.mp yes)
    exact ((pinned x nm).mp hit) ▸ nm
  · intro nm
    exact ⟨valid.mpr (named_valid Z real ze zw idx cr nm),(pinned _ nm).mpr rfl⟩

-- Actual p,r,s, original real f,g, four HC names of w,f,g,deck.
noncomputable def vpRawRowsReal (φ:Kh_form_m 7) : Rt_form_m 9 :=
  .existsR (.existsR (.existsR (.conj (vpRawPin 6 7 2 3)
    (.conj (vpRawPin 6 7 1 4) (.conj (vpRawPin 6 7 0 5)
      (kc_hc_compile_m φ 6 7 (fun i=>[8,9,10,11,2,1,0].get i)))))))
attribute [local irreducible] vpRawPin

theorem vp_raw_rows_real_read {w R z f g A p r s:M.Domain}
    (real:Baire_d I w R) (dc:Dc_d I w) (ze:∀x,¬M.mem x z) (zw:M.mem z w)
    (idx:Kc_index_d I w f g) (sub:M.MemberSubset A R) (pr:M.mem p R) (rr:M.mem r R) (sr:M.mem s R)
    (φ:Kh_form_m 7) (u:Fin 4→M.Domain) (b:Fin 4→M.Domain) (names:∀i,Kh_name_d w z f g (b i) (u i)) :
    Rt_truth_d A R (vpRawRowsReal φ) (Fin.cases p (Fin.cases r (Fin.cases s (Fin.cases f (Fin.cases g b)))))↔
      Kh_truth_d A (Kh_counted_d w) φ (fun i=>[u 0,u 1,u 2,u 3,p,r,s].get i) := by
  let env:Fin 9→M.Domain:=Fin.cases p (Fin.cases r (Fin.cases s (Fin.cases f (Fin.cases g b))))
  let ext a d e:Fin 12→M.Domain:=Fin.cases e (Fin.cases d (Fin.cases a env))
  let t:Fin 7→Fin 12:=fun i=>[8,9,10,11,2,1,0].get i
  let dst:Fin 7→M.Domain:=fun i=>[u 0,u 1,u 2,u 3,p,r,s].get i
  have pinP a d e (ar:M.mem a R):Rt_truth_d A R (vpRawPin 6 7 2 3) (ext a d e)↔Kh_name_d w z f g a p :=
    vp_raw_pin_read Z real dc ze zw idx (ext a d e) 6 7 rfl rfl 2 3 ar pr
  have pinR a d e (dr:M.mem d R):Rt_truth_d A R (vpRawPin 6 7 1 4) (ext a d e)↔Kh_name_d w z f g d r :=
    vp_raw_pin_read Z real dc ze zw idx (ext a d e) 6 7 rfl rfl 1 4 dr rr
  have pinS a d e (er:M.mem e R):Rt_truth_d A R (vpRawPin 6 7 0 5) (ext a d e)↔Kh_name_d w z f g e s :=
    vp_raw_pin_read Z real dc ze zw idx (ext a d e) 6 7 rfl rfl 0 5 er sr
  have read a d e (an:Kh_name_d w z f g a p) (dn:Kh_name_d w z f g d r) (en:Kh_name_d w z f g e s):
      Rt_truth_d A R (kc_hc_compile_m φ 6 7 t) (ext a d e)↔Kh_truth_d A (Kh_counted_d w) φ dst := by
    have nm:∀i,Kh_name_d w z f g ((ext a d e) (t i)) (dst i):=
      Fin.cases (names 0) (Fin.cases (names 1) (Fin.cases (names 2) (Fin.cases (names 3) (Fin.cases an (Fin.cases dn (Fin.cases en (fun i=>i.elim0)))))))
    exact kc_hc_compile_truth_l Z real.1 dc ze zw (fun r=>(real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩)
      sub φ 6 7 t (ext a d e) dst idx nm
  change (∃a,M.mem a R∧∃d,M.mem d R∧∃e,M.mem e R∧Rt_truth_d A R (vpRawPin 6 7 2 3) (ext a d e)∧
    Rt_truth_d A R (vpRawPin 6 7 1 4) (ext a d e)∧Rt_truth_d A R (vpRawPin 6 7 0 5) (ext a d e)∧
    Rt_truth_d A R (kc_hc_compile_m φ 6 7 t) (ext a d e))↔_
  constructor
  · rintro ⟨a,ar,d,dr,e,er,pa,rd,se,h⟩
    exact (read a d e ((pinP a d e ar).mp pa) ((pinR a d e dr).mp rd) ((pinS a d e er).mp se)).mp h
  · intro hit
    obtain ⟨a,ar,an⟩:=counted_real_name_exists Z real zw idx pr
    obtain ⟨d,dr,dn⟩:=counted_real_name_exists Z real zw idx rr
    obtain ⟨e,er,en⟩:=counted_real_name_exists Z real zw idx sr
    exact ⟨a,ar,d,dr,e,er,(pinP a d e ar).mpr an,(pinR a d e dr).mpr dn,(pinS a d e er).mpr en,(read a d e an dn en).mpr hit⟩

#print axioms vp_raw_rows_real_read
end UltimateL.RouteCol
