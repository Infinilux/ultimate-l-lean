import UBScaleRankIdentity
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingProjection

/-! Downward measure-core comparison for restricted ordinal quotients.
The generic embedding need not be member-full: we do NOT demand
j(A)=j''A, nor j''A∈j(μ). Only the large-set downward core actually
given by Steel Lemma 4.5(1) is used. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {D E θ U V j f g f' g' : M.Domain}

def CorePullback (U V j : M.Domain) : Prop :=
  ∀ B, M.mem B V → ∃ A, M.mem A U ∧
    ∀ i, M.mem i A → ∃ l, M.mem l B ∧ Rd_entry_d i l j

def ModMatch (θ U j f g : M.Domain) : Prop :=
  ∃ A, M.mem A U ∧ ∀ i, M.mem i A →
    ∃ l a, Rd_entry_d i l j ∧ M.mem a θ ∧ Rd_entry_d i a f ∧ Rd_entry_d l a g

theorem match_pair_core
    (u : FilterZF.IsFilter_d D U)
    (jf : M.IsSetFunction I j) (core : CorePullback U V j)
    (h : ModMatch θ U j f g) (h' : ModMatch θ U j f' g')
    {B : M.Domain} (bv : M.mem B V) :
    ∃ A, M.mem A U ∧ ∀ i, M.mem i A →
      ∃ l a b, M.mem l B ∧ M.mem a θ ∧ M.mem b θ ∧
        Rd_entry_d i a f ∧ Rd_entry_d i b f' ∧ Rd_entry_d l a g ∧ Rd_entry_d l b g' := by
  obtain ⟨A₀,au,read₀⟩ := core B bv
  obtain ⟨A₁,a₁,read₁⟩ := h
  obtain ⟨A₂,a₂,read₂⟩ := h'
  obtain ⟨K,ku,k₀,k₁⟩ := u.2.2.2 A₀ A₁ au a₁
  obtain ⟨A,aa,aK,a₂'⟩ := u.2.2.2 K A₂ ku a₂
  refine ⟨A,aa,?_⟩
  intro i ia
  obtain ⟨l,lb,il⟩ := read₀ i (k₀ i (aK i ia))
  obtain ⟨l',a,il',aθ,fa,ga⟩ := read₁ i (k₁ i (aK i ia))
  obtain ⟨l'',b,il'',bθ,fb,gb⟩ := read₂ i (a₂' i ia)
  obtain rfl := jf.2 i l l' il il'
  obtain rfl := jf.2 i l l'' il il''
  exact ⟨l,a,b,lb,aθ,bθ,fa,fb,ga,gb⟩

include Z in
theorem measured_eq_pulls
    (u : FilterZF.IsFilter_d D U)
    (jf : M.IsSetFunction I j) (core : CorePullback U V j)
    (gf : M.IsSetFunction I g) (gf' : M.IsSetFunction I g')
    (h : ModMatch θ U j f g) (h' : ModMatch θ U j f' g')
    (eq : Internal.Rp_eq_d θ V g g') : Internal.Rp_eq_d θ U f f' := by
  obtain ⟨B,bv,law⟩ := eq
  obtain ⟨A,au,read⟩ := match_pair_core Z u jf core h h' bv
  refine ⟨A,au,?_⟩
  intro i ia
  obtain ⟨l,a,b,lb,aθ,bθ,fa,fb,ga,gb⟩ := read i ia
  obtain ⟨c,cθ,gc,gc'⟩ := law l lb
  obtain rfl := gf.2 l c a gc ga
  obtain rfl := gf'.2 l c b gc' gb
  exact ⟨c,cθ,fa,fb⟩

include Z in
theorem measured_lt_pulls
    (u : FilterZF.IsFilter_d D U)
    (jf : M.IsSetFunction I j) (core : CorePullback U V j)
    (gf : M.IsSetFunction I g) (gf' : M.IsSetFunction I g')
    (h : ModMatch θ U j f g) (h' : ModMatch θ U j f' g')
    (lt : ∃ B, M.mem B V ∧ ∀ l, M.mem l B → Rq_point_d θ g g' l) :
    ∃ A, M.mem A U ∧ ∀ i, M.mem i A → Rq_point_d θ f f' i := by
  obtain ⟨B,bv,law⟩ := lt
  obtain ⟨A,au,read⟩ := match_pair_core Z u jf core h h' bv
  refine ⟨A,au,?_⟩
  intro i ia
  obtain ⟨l,a,b,lb,aθ,bθ,fa,fb,ga,gb⟩ := read i ia
  obtain ⟨c,cθ,d,dθ,gc,gd,cd⟩ := law l lb
  obtain rfl := gf.2 l c a gc ga
  obtain rfl := gf'.2 l d b gd gb
  exact ⟨c,cθ,d,dθ,fa,fb,cd⟩

variable {G H α β q r C : M.Domain}

include Z in
theorem core_pair_correspondence
    (qdef : RestrictedRankChart Z D θ U G α q)
    (rdef : RestrictedRankChart Z E θ V H β r)
    (u : FilterZF.IsFilter_d D U)
    (jf : M.IsSetFunction I j) (core : CorePullback U V j)
    (matchC : ∀ f g, M.mem f G → M.mem g H → Rd_entry_d f g C → ModMatch θ U j f g)
    (left : ∀ f, M.mem f G → ∃ g, M.mem g H ∧ Rd_entry_d f g C)
    (right : ∀ g, M.mem g H → ∃ f, M.mem f G ∧ Rd_entry_d f g C) :
    α=β ∧ ∀ f g a b, Rd_entry_d f g C → Rd_entry_d f a q → Rd_entry_d g b r → a=b := by
  have compat f f' g g' (fg : M.mem f G) (f'g : M.mem f' G) (gh : M.mem g H) (g'h : M.mem g' H)
    (fgc : Rd_entry_d f g C) (f'g'c : Rd_entry_d f' g' C) :
      (Internal.Rp_eq_d θ U f f' ↔ Internal.Rp_eq_d θ V g g') ∧
      ((∃ A, M.mem A U ∧ ∀ i, M.mem i A → Rq_point_d θ f f' i) ↔
       (∃ B, M.mem B V ∧ ∀ j, M.mem j B → Rq_point_d θ g g' j)) := by
    have h := matchC f g fg gh fgc
    have h' := matchC f' g' f'g g'h f'g'c
    have gf := (fn0_function_l K (rdef.values g gh)).1
    have gf' := (fn0_function_l K (rdef.values g' g'h)).1
    have eqDown := measured_eq_pulls Z u jf core gf gf' h h'
    have ltDown := measured_lt_pulls Z u jf core gf gf' h h'
    have revDown := measured_lt_pulls Z u jf core gf' gf h' h
    obtain ⟨a,aa,fa⟩ := qdef.rank.2.2 f fg
    obtain ⟨a',a'a,fa'⟩ := qdef.rank.2.2 f' f'g
    obtain ⟨b,bb,gb⟩ := rdef.rank.2.2 g gh
    obtain ⟨b',b'b,gb'⟩ := rdef.rank.2.2 g' g'h
    have qa := qdef.read f f' a a' fa fa'
    have qb := rdef.read g g' b b' gb gb'
    have qr := qdef.read f' f a' a fa' fa
    have rr := rdef.read g' g b' b gb' gb
    refine ⟨⟨?_,eqDown⟩,⟨?_,ltDown⟩⟩
    · intro eq
      have same := qa.1.mpr eq
      rcases KP.ordinal_trichotomy_l K (rdef.ordinal.mem bb) (rdef.ordinal.mem b'b) with e | lt | gt
      · exact qb.1.mp e
      · exact (KP.mem_irrefl_d K a (same.symm ▸ qa.2.mpr (ltDown (qb.2.mp lt)))).elim
      · exact (KP.mem_irrefl_d K a (same.symm ▸ qr.2.mpr (revDown (rr.2.mp gt)))).elim
    · intro lt
      have lower := qa.2.mpr lt
      rcases KP.ordinal_trichotomy_l K (rdef.ordinal.mem bb) (rdef.ordinal.mem b'b) with e | lt' | gt
      · have same := qa.1.mpr (eqDown (qb.1.mp e))
        exact (KP.mem_irrefl_d K a (same.symm ▸ lower)).elim
      · exact qb.2.mp lt'
      · have upper := qr.2.mpr (revDown (rr.2.mp gt))
        exact (KP.mem_irrefl_d K a ((qdef.ordinal.mem aa).transitive a' upper a lower)).elim
  exact restricted_quotient_rank_identity Z qdef rdef left right
    (fun f f' g g' fg f'g gh g'h a b => (compat f f' g g' fg f'g gh g'h a b).1)
    (fun f f' g g' fg f'g gh g'h a b => (compat f f' g g' fg f'g gh g'h a b).2)

#print axioms match_pair_core
#print axioms measured_eq_pulls
#print axioms measured_lt_pulls
#print axioms core_pair_correspondence
end UltimateL.HODSeat.UBScaleSource
