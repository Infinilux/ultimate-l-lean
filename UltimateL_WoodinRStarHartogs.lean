import UltimateL_WoodinBoundedHomReturn

/-!
# The height of an aligned ordinary collapse is precisely ω₁ of N

This checks a non-vacuity boundary for the return argument. We do not
place an internal ω-cofinal sequence for the height in N. The height
itself cannot become countable in N: the real coding such a countable
ordinal would occur in a bounded stage which preserves its cardinality.
Conversely every smaller ordinal is already countable at a proper cut.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures
universe u v z

private theorem counted_iff {L : Structure.{u}} (W : L.Models ZF) {w α : L.Domain}
    (hw : L.IsOmega w) (oa : L.IsOrdinal α) :
    Kh_counted_d w α ↔ L.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) α w := by
  let J := kp_pair_l (ZF.modelsKP W)
  constructor
  · rintro ⟨T,h,cover⟩
    have fn := fn0_function_l (ZF.modelsKP W) cover.2.2.1
    have inj : L.IsSetInjective J h := fun a c i ai ci =>
      cover.2.2.2 a (fn.input_mem_of_pairMember ai) c (fn.input_mem_of_pairMember ci) i
        (fn.output_mem_of_pairMember ai) ai ci
    obtain ⟨s,si⟩ := ZF.exists_inclusionInjection W J (cover.1 α cover.2.1)
    exact ZF.exists_compositionInjection W J si (show L.IsSetInjectionFromTo J h T w from ⟨fn,inj⟩)
  · intro cnt
    obtainₛ T,ins := ⟪α ∪ {α}⟫
    obtain ⟨h,fn,inj⟩ := ZF.countable_insert_l J W hw cnt ins
    refine ⟨T,h,?_,(ins α).mpr (.inr rfl),fn0_of_function_l (ZF.modelsKP W) fn,
      fun a _ b _ y _ => inj a b y⟩
    intro a ha b hb
    rcases (ins a).mp ha with h | rfl
    · exact (ins b).mpr (.inl (oa.transitive a h b hb))
    · exact (ins b).mpr (.inl hb)

/-- One particular HC code suffices. The target need not contain all
reals of the background in which the rooted comparison is made. -/
theorem hc_return_of_single_root_code {L : Structure.{u}} {V : Structure.{z}}
    (W : L.Models ZF) (WV : V.Models ZF) (u : FullMap L V)
    {w f g b : L.Domain} {D T F x a : V.Domain}
    (hw : L.IsOmega w) (dc : Dc_d (kp_pair_l (ZF.modelsKP W)) w)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g)
    (bf : Fn0_d w w b) (empty : ∀ t, ¬ V.mem t a)
    (upper : Kc_iso_d (u.map w) a (u.map f) (u.map g) (u.map b) D T F x) :
    ∃ y, Kh_counted_d w y ∧ u.map y = x := by
  obtain ⟨o,no,ow⟩ := hw.1.1
  have zero (t) : ¬ V.mem t (u.map o) := by
    intro ht
    obtain ⟨r,hr,_⟩ := (u.full o t).mp ht
    exact no r hr
  obtain rfl : a = u.map o := WV.1.eq_of_same_members _ _ fun t =>
    ⟨fun h => (empty t h).elim,fun h => (zero t h).elim⟩
  have wn := image_omega_kp_l u.map u.inj u.full W (ZF.modelsKP WV) hw
  have col := idx.image_l W WV u.map u.inj u.full hw
  obtain ⟨R,lo⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP W)) W hw
  obtain ⟨R',hi⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP WV)) WV wn
  have old y : L.mem y R ↔ Fn0_d w w y :=
    (lo.2 y).trans ⟨fn0_of_function_l (ZF.modelsKP W),fn0_function_l (ZF.modelsKP W)⟩
  have re y : V.mem y R' ↔ Fn0_d (u.map w) (u.map w) y :=
    (hi.2 y).trans ⟨fn0_of_function_l (ZF.modelsKP WV),fn0_function_l (ZF.modelsKP WV)⟩
  have sub : V.MemberSubset (u.map R) R' := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := (u.full R y).mp hy
    exact (re _).mpr (image_fn0_weak_l (ZF.modelsKP W) WV.1 u.map u.inj u.full ((old c).mp hc))
  have valid := upper.valid_l WV (A:=u.map R) wn zero (u.mem.mpr ow) re col
    (image_fn0_weak_l (ZF.modelsKP W) WV.1 u.map u.inj u.full bf)
  let row : Fin 3 → L.Domain := fun t => [f,g,b].get t
  have eq : u.map ∘ row = (fun t : Fin 3 => [u.map f,u.map g,u.map b].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t => Fin.elim0 t))))
  have good : Rt_truth_d R R kc_valid_t row := by
    rw [rt_truth_of_full_real_set u,eq]
    exact ⟨valid.1,fun ⟨r,hr,desc⟩ => valid.2 ⟨r,sub r hr,desc⟩⟩
  obtain ⟨y,hy,D',T',F',low⟩ := kc_valid_name_l W hw dc no ow old idx ((old b).mpr bf) good
  have moved := low.image_l W WV u.map u.inj u.full
  have refl := (kc_eq_truth_l WV wn col zero (u.mem.mpr ow)
    (A:=R') (fun t => (re t).mpr) upper upper).mpr rfl
  exact ⟨y,hy,(kc_eq_truth_l WV wn col zero (u.mem.mpr ow)
    (A:=R') (fun t => (re t).mpr) moved upper).mp refl⟩

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e
variable {N : Structure.{v}} {V : Structure.{z}} (ZN : N.Models ZF) (ZV : V.Models ZF)
    (k : FullMap M N) (i : FullMap E V) (j : FullMap N V)
    (square : ∀ x, i.map (e.map x) = j.map (k.map x))
    {R : N.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w) R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w))
    {Rₑ : E.Domain} (star : ∀ x, E.mem x Rₑ ↔ StandardRStar Z w δ P U G x)
    (align : i.map Rₑ = j.map R)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
include hi g eg ZV square real star align

/-- For each HC object of N, find a particular stage in which its real
code and the object itself both exist. No uniform stage is assumed. -/
theorem hc_born_from_alignment (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    {x : N.Domain} (cnt : Kh_counted_d (k.map w) x) :
    ∃ s : Stage, ∃ y, Kh_counted_d (s.j.map w) y ∧ i.map (s.i.map y) = j.map x := by
  obtain ⟨f,h,idx⟩ := kc_index_exists_l Z hw
  have col := idx.image_l Z ZN k.map k.inj k.full hw
  obtain ⟨o,no,ow⟩ := real.1.1.1
  obtain ⟨T,r,cover⟩ := cnt
  obtain ⟨b,D,F,bf,low⟩ := kc_object_encode_l ZN real.1 ow col cover
  have br := (real.2 b).mpr (fn0_function_l (ZF.modelsKP ZN) bf.1)
  obtain ⟨a,ar,ab⟩ := (i.full Rₑ _).mp (align.symm ▸ j.mem.mpr br)
  obtain ⟨_,_,_,_,lt,_,_,_⟩ := (star _).mp ar
  obtain ⟨s,_⟩ := ordinary_hc_stage_exists_at (C:=C) (e:=e) hi g eg hw od lt
  obtain ⟨t,_,b',fb,ea⟩ := (standard_after_iff C hi g eg hw od
    (show Stage from s) a).mp ((star a).mp ar)
  let u := t.i.composed i
  have comm (p : M.Domain) : u.map (t.j.map p) = j.map (k.map p) :=
    (congrArg i.map (t.square p)).trans (square p)
  have eq : u.map b' = j.map b := (congrArg i.map ea).trans ab
  have up := low.image_l ZN ZV j.map j.inj j.full
  rw [← comm,← comm,← comm,← eq] at up
  have empty (p : V.Domain) : ¬ V.mem p (j.map o) := by
    intro po
    obtain ⟨v,hv,_⟩ := (j.full o _).mp po
    exact no v hv
  let W := ZFC.models_zf_l t.zfc
  have tw := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) hw
  have dc' := ZFC.dc_l (kp_pair_l (ZF.modelsKP W)) t.zfc tw
  exact ⟨t,hc_return_of_single_root_code W ZV u tw dc' (idx.image_l Z W t.j.map t.j.inj t.j.full hw) fb empty up⟩

/-- An internal countable enumeration of the height in N is impossible. -/
theorem aligned_height_not_countable (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ) :
    ¬ N.CardinalLessOrEqual IN (k.map δ) (k.map w) := by
  intro cnt
  have ox := image_ordinal_l k.map k.inj k.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZN)) card.1.1
  obtain ⟨s,y,small,eq⟩ := hc_born_from_alignment C hi g eg ZN ZV k i j square real star align
    hw card.1.1 ((counted_iff ZN real.1 ox).mpr cnt)
  have same : y = s.j.map δ := s.i.inj (i.inj (eq.trans
    ((congrArg i.map (s.square δ)).trans (square δ)).symm))
  subst y
  let W := ZFC.models_zf_l s.zfc
  let J := kp_pair_l (ZF.modelsKP W)
  have sw := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP W) hw
  have od := image_ordinal_l s.j.map s.j.inj s.j.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP W)) card.1.1
  have back := (counted_iff W sw od).mp small
  obtain ⟨κ,d,t,_,last,inj,_,_⟩ := filter_coding_stage C hi g eg hw card s
  have kd := card.1.1.transitive t.α t.lt κ last.predecessor_mem
  have id := ZF.exists_inclusionInjection Z I (show M.MemberSubset w w from fun _ h => h)
  have strict : s.model.CardinalLess J (s.j.map w) (s.j.map δ) :=
    checked_tail_size_below C (Levy.poset Z s.low) s.gen s.j s.ground hw card.2 card.1 kd
      card.2 ⟨d,inj⟩ id
  exact strict.2 (ZF.equinumerous_of_cardinalLessOrEqual W J strict.1 back)

#print axioms hc_return_of_single_root_code
#print axioms hc_born_from_alignment
#print axioms aligned_height_not_countable

include dc in
/-- Exact height, calculated in N. In particular a proposed HOD ground
must use the correct ordinal, even if the ambient V has more reals. -/
theorem aligned_height_hartogs (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ) :
    N.IsHartogsNumber IN (k.map δ) (k.map w) := by
  have od := image_ordinal_l k.map k.inj k.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZN)) card.1.1
  refine ⟨od,fun b ob => ?_⟩
  constructor
  · intro bd
    obtain ⟨α,ad,rfl⟩ := (k.full δ b).mp bd
    obtain ⟨s,sa⟩ := ordinary_hc_stage_exists_at (C:=C) (e:=e) hi g eg hw card.1.1 ad
    obtain ⟨κ,_,t,ak,_,_,_,cnt⟩ := filter_coding_stage C hi g eg hw card s
    have sub : M.MemberSubset α κ := sa ▸ ak
    let W := ZFC.models_zf_l t.zfc
    let J := kp_pair_l (ZF.modelsKP W)
    have tw := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W) hw
    have oa := image_ordinal_l t.j.map t.j.inj t.j.full Z.1
      (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP W)) (card.1.1.mem ad)
    obtain ⟨d,di⟩ := ZF.exists_inclusionInjection W J
      ((image_subset_iff_l t.j.map t.j.inj t.j.full).mpr sub)
    obtain ⟨r,ri⟩ := cnt
    have small := (counted_iff W tw oa).mpr (ZF.exists_compositionInjection W J di ri)
    obtain ⟨f,h,idx⟩ := kc_index_exists_l Z hw
    let u := t.i.composed i
    have comm (x : M.Domain) : u.map (t.j.map x) = j.map (k.map x) :=
      (congrArg i.map (t.square x)).trans (square x)
    have all r (fr : Fn0_d (t.j.map w) (t.j.map w) r) :
        ∃ y, N.mem y R ∧ j.map y = u.map r := by
      have key := (star _).mpr (standard_of_stage C hi g eg hw card.1.1 t fr)
      exact (j.full R _).mp (align ▸ i.mem.mpr key)
    obtain ⟨y,hy,eq⟩ := bounded_hc_return W ZN ZV u j tw real dc
      (idx.image_l Z W t.j.map t.j.inj t.j.full hw) (idx.image_l Z ZN k.map k.inj k.full hw)
      (comm w) (comm f) (comm h) all small
    have ey := j.inj (eq.trans (comm α))
    exact (counted_iff ZN real.1 ob).mp (ey ▸ hy)
  · intro small
    have no := aligned_height_not_countable C hi g eg ZN ZV k i j square real star align hw card
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZN) ob od with eq | lt | gt
    · exact (no (eq ▸ small)).elim
    · exact lt
    · obtain ⟨d,di⟩ := ZF.exists_inclusionInjection ZN IN (ob.transitive.memberSubset gt)
      obtain ⟨r,ri⟩ := small
      exact (no (ZF.exists_compositionInjection ZN IN di ri)).elim

#print axioms aligned_height_hartogs
end UltimateL.Intro.WeakCollapse.ProductLevy
