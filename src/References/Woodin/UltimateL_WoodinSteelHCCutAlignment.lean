import UltimateL_WoodinSteelHCCutPacket
import UltimateL_WoodinSteelInternalRoot
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeCollapse

/-! # Equal real sets identify the hereditarily countable parts of two bounded copies

The ambient comparison can have additional reals. Only the two actual
real carriers are identified inside it, and the tower models may be
illfounded outside their chosen windows. Each direction constructs the
same rooted real code and decodes it on the other side. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v z u' v'
structure SteelHCWindow (K : Structure.{u}) (M : Structure.{v}) (V : Structure.{z}) where
  inside : FullMap K M
  out : FullMap K V
  model : M.Models ZF
  w : K.Domain
  zero : K.Domain
  f : K.Domain
  g : K.Domain
  R : K.Domain
  budget : K.Domain
  χ : M.Domain
  numbers : M.IsOmega (inside.map w)
  empty : ∀ t, ¬ M.mem t (inside.map zero)
  zw : M.mem (inside.map zero) (inside.map w)
  index : Kc_index_d (kp_pair_l (ZF.modelsKP model)) (inside.map w) (inside.map f) (inside.map g)
  baire : Baire_d (kp_pair_l (ZF.modelsKP model)) (inside.map w) (inside.map R)
  dc : Dc_d (kp_pair_l (ZF.modelsKP model)) (inside.map w)
  lim : M.IsLimitOrdinal χ
  above : M.mem (inside.map w) χ
  hereditary : H_d (kp_pair_l (ZF.modelsKP model)) χ (inside.map budget)

variable {K : Structure.{u}} {M : Structure.{v}} {V : Structure.{z}}

private theorem mapThree {A B : Type _} (m : A → B) (x y z : A) :
    m ∘ (fun i : Fin 3 => [x,y,z].get i) = fun i => [m x,m y,m z].get i :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))

private theorem SteelHCWindow.reals (s : SteelHCWindow K M V) (b : M.Domain) :
    M.mem b (s.inside.map s.R) ↔ Fn0_d (s.inside.map s.w) (s.inside.map s.w) b :=
  (s.baire.2 b).trans ⟨fn0_of_function_l (ZF.modelsKP s.model),fn0_function_l (ZF.modelsKP s.model)⟩

private theorem SteelHCWindow.truth (s : SteelHCWindow K M V) (b : K.Domain) :
    Rt_truth_d s.R s.R kc_valid_t (fun i => [s.f,s.g,b].get i) ↔
    Rt_truth_d (s.inside.map s.R) (s.inside.map s.R) kc_valid_t
      (fun i => [s.inside.map s.f,s.inside.map s.g,s.inside.map b].get i) := by
  exact (rt_truth_of_full_real_set s.inside (A:=s.R) (R:=s.R) kc_valid_t
    (fun i => [s.f,s.g,b].get i)).trans (Iff.of_eq (congrArg
      (Rt_truth_d (M:=M) (s.inside.map s.R) (s.inside.map s.R) kc_valid_t) (mapThree s.inside.map s.f s.g b)))

private theorem SteelHCWindow.encode (s : SteelHCWindow K M V) {x : M.Domain}
    (hx : Kh_counted_d (s.inside.map s.w) x) :
    ∃ a b D T F, s.inside.map a = x ∧ K.mem b s.R ∧
      Rt_truth_d s.R s.R kc_valid_t (fun i => [s.f,s.g,b].get i) ∧
      Kc_iso_d s.w s.zero s.f s.g b D T F a := by
  let l := s.inside
  obtain ⟨a,b,D,T,F,eq,fK,cert⟩ := hc_bounded_collapse_packet l s.model s.numbers s.zw
    s.index s.lim s.above s.hereditary hx
  have moved := (hc_rooted_code_in_full_cut l s.model.1).mp cert
  have fn : Fn0_d (l.map s.w) (l.map s.w) (l.map b) := by
    let ρ : Env K 3 := ⟨fun i => [s.w,s.w,b].get i,fun _ => s.w⟩
    let v : Fin 3 → Term 3 := .bound
    have extK : Extensional K := by
      refine ⟨fun x y h => l.inj (s.model.1.eq_of_same_members _ _ ?_)⟩
      intro t
      rw [l.full,l.full]
      exact exists_congr (fun j => and_congr (h j) Iff.rfl)
    exact (fn0_sat_l s.model.1 (image_env_l l.map ρ) (v 0) (v 1) (v 2)).mp
      ((delta0_image_l l.map l.inj l.full (fn0_delta_l ..) ρ).mp
        ((fn0_sat_l extK ρ (v 0) (v 1) (v 2)).mpr fK))
  exact ⟨a,b,D,T,F,eq,l.mem.mp ((s.reals _).mpr fn),(s.truth b).mpr
    (moved.valid_l s.model s.numbers s.empty s.zw s.reals s.index fn),cert⟩

private theorem SteelHCWindow.decode (s : SteelHCWindow K M V) {b : K.Domain} (br : K.mem b s.R)
    (ok : Rt_truth_d s.R s.R kc_valid_t (fun i => [s.f,s.g,b].get i)) :
    ∃ a D T F, Kh_counted_d (s.inside.map s.w) (s.inside.map a) ∧ Kc_iso_d s.w s.zero s.f s.g b D T F a := by
  let l := s.inside
  let Z := s.model
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨x,hx,D,T,F,cert⟩ := kc_valid_name_l Z s.numbers s.dc s.empty s.zw s.reals s.index
    (l.mem.mpr br) ((s.truth b).mp ok)
  obtain ⟨h,cover⟩ := cert.cover_kp_l (ZF.modelsKP Z)
  have wH := ZF.h_ordinal_l I Z s.lim s.hereditary s.above
  have dH := ZF.h_subsets_l I Z s.lim s.hereditary wH D cert.1
  have tH := (kh_cover_members_l Z s.numbers s.lim s.above s.hereditary cover).1
  have fH := kq_function_hmem_l Z s.numbers s.lim s.above s.hereditary dH tH (fn0_function_l (ZF.modelsKP Z) cert.fn_l)
  have xH := ZF.h_transitive_l I Z s.hereditary T tH x cover.2.1
  obtain ⟨a,_,rfl⟩ := (l.full s.budget x).mp xH
  obtain ⟨D,_,rfl⟩ := (l.full s.budget D).mp dH
  obtain ⟨T,_,rfl⟩ := (l.full s.budget T).mp tH
  obtain ⟨F,_,rfl⟩ := (l.full s.budget F).mp fH
  exact ⟨a,D,T,F,hx,(hc_rooted_code_in_full_cut l Z.1).mpr cert⟩

variable {L : Structure.{u'}} {N : Structure.{v'}}

/-- Uniqueness of the root of two set-coded collapses of the same real.
Internal ZF suffices, even if the host membership relation is ill-founded. -/
abbrev SteelRootRigid (V : Structure.{z}) : Prop :=
  ∀ {ω z f g b D T F x D' T' G y : V.Domain},
    Kc_iso_d ω z f g b D T F x → Kc_iso_d ω z f g b D' T' G y → x = y

/-- Each actual HC object has the same image as an actual HC object of
the other model. No ZF on either window and no pre-aligned HC carrier. -/
theorem steel_bounded_hc_transfer_of_rigid (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (ext : Extensional V) (rigid : SteelRootRigid V)
    (w : a.out.map a.w = b.out.map b.w) (zero : a.out.map a.zero = b.out.map b.zero)
    (f : a.out.map a.f = b.out.map b.f) (g : a.out.map a.g = b.out.map b.g)
    (rs : a.out.map a.R = b.out.map b.R)
    (x : M.Domain) (hx : Kh_counted_d (a.inside.map a.w) x) :
    ∃ x₀ : K.Domain, ∃ y : L.Domain, a.inside.map x₀ = x ∧ a.out.map x₀ = b.out.map y ∧
      Kh_counted_d (b.inside.map b.w) (b.inside.map y) := by
  obtain ⟨x₀,c,D,T,F,eq,cR,ok,cert⟩ := a.encode hx
  have cIn : V.mem (a.out.map c) (b.out.map b.R) := rs ▸ a.out.mem.mpr cR
  obtain ⟨d,dR,dc⟩ := (b.out.full b.R _).mp cIn
  have aok := (rt_truth_of_full_real_set a.out (A:=a.R) (R:=a.R) kc_valid_t
    (fun i => [a.f,a.g,c].get i)).mp ok
  rw [mapThree,rs,f,g,← dc] at aok
  have bok := (rt_truth_of_full_real_set b.out (A:=b.R) (R:=b.R) kc_valid_t
    (fun i => [b.f,b.g,d].get i)).mpr (mapThree b.out.map b.f b.g d |>.symm ▸ aok)
  obtain ⟨y,D',T',F',counted,other⟩ := b.decode dR bok
  have top := (hc_rooted_code_in_full_cut a.out ext).mp cert
  rw [w,zero,f,g,← dc] at top
  exact ⟨x₀,y,eq,rigid top ((hc_rooted_code_in_full_cut b.out ext).mp other),counted⟩

/-- Each actual HC object has the same image as an actual HC object of
the other model. No ZF on either window and no pre-aligned HC carrier. -/
theorem steel_bounded_hc_transfer (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (ext : Extensional V) (wf : WellFounded V.mem)
    (w : a.out.map a.w = b.out.map b.w) (zero : a.out.map a.zero = b.out.map b.zero)
    (f : a.out.map a.f = b.out.map b.f) (g : a.out.map a.g = b.out.map b.g)
    (rs : a.out.map a.R = b.out.map b.R)
    (x : M.Domain) (hx : Kh_counted_d (a.inside.map a.w) x) :
    ∃ x₀ : K.Domain, ∃ y : L.Domain, a.inside.map x₀ = x ∧ a.out.map x₀ = b.out.map y ∧
      Kh_counted_d (b.inside.map b.w) (b.inside.map y) := by
  exact steel_bounded_hc_transfer_of_rigid a b ext (fun h k => h.root_eq_l ext wf k) w zero f g rs x hx

/-- Two actual set-coded HC carriers coincide in the comparison ambient
from equal real sets and fixed real-coding coordinates. -/
theorem steel_bounded_hc_carriers_eq (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (ext : Extensional V) (wf : WellFounded V.mem)
    (w : a.out.map a.w = b.out.map b.w) (zero : a.out.map a.zero = b.out.map b.zero)
    (f : a.out.map a.f = b.out.map b.f) (g : a.out.map a.g = b.out.map b.g)
    (rs : a.out.map a.R = b.out.map b.R) {H : K.Domain} {H' : L.Domain}
    (left : ∀ x, M.mem x (a.inside.map H) ↔ Kh_counted_d (a.inside.map a.w) x)
    (right : ∀ x, N.mem x (b.inside.map H') ↔ Kh_counted_d (b.inside.map b.w) x) :
    a.out.map H = b.out.map H' := by
  apply ext.eq_of_same_members
  intro z
  rw [a.out.full,b.out.full]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨x₀,y,eq,im,hy⟩ := steel_bounded_hc_transfer a b ext wf w zero f g rs _
      ((left _).mp (a.inside.mem.mpr hx))
    exact ⟨y,b.inside.mem.mp ((right _).mpr hy),im.symm.trans (congrArg a.out.map (a.inside.inj eq))⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨y₀,x,eq,im,hx⟩ := steel_bounded_hc_transfer b a ext wf w.symm zero.symm f.symm g.symm rs.symm _
      ((right _).mp (b.inside.mem.mpr hy))
    exact ⟨x,a.inside.mem.mp ((left _).mpr hx),im.symm.trans (congrArg b.out.map (b.inside.inj eq))⟩

#print axioms steel_bounded_hc_transfer
#print axioms steel_bounded_hc_carriers_eq
end UltimateL.Intro.WeakCollapse
