import UltimateL_WoodinGHColumnUB

/-! Apply the signed minimum principle only after verifying universal
Baireness inside the reflected ZFC cut. No degree bound or OD hypothesis
for the lower parameter is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhUBMinimum : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC), (∃ f : Nat → V.Domain, Function.Surjective f) →
    Wd_proper_d (pairs C) → ∀ {ω R B S}, Baire_d (pairs C) ω R → V.MemberSubset B R →
    UniversalBaire (M := V) ω R B → ∀ seed : Seed (M := V) B R S,
    let D := ZFC.models_zf_l C
    let L := la_model_zf_l S D seed.transitive
    ∀ v F, Baire_d (kp_pair_l (ZF.modelsKP L)) v (seed.real D) →
      Fseq_space_d (kp_pair_l (ZF.modelsKP L)) v v F → GhDegreeMinimum L (seed.real D) F

theorem gh_count_submodel {V N : Structure.{0}} (count : ∃ f : Nat → V.Domain, Function.Surjective f)
    (e : N.Domain → V.Domain) (inj : Function.Injective e) :
    ∃ g : Nat → N.Domain, Function.Surjective g := by
  classical
  obtain ⟨f,surj⟩ := count
  obtain ⟨z⟩ := N.nonempty
  refine ⟨fun i => if h : ∃ x, e x = f i then h.choose else z,fun x => ?_⟩
  obtain ⟨i,hi⟩ := surj (e x)
  have h : ∃ y, e y = f i := ⟨x,hi.symm⟩
  exact ⟨i,(dite_eq_left h).trans (inj (h.choose_spec.trans hi))⟩

variable (d : RankCut W)
local_alias "K" => d.model W
variable (k : K.Models ZFC)
local_alias "D" => ZFC.models_zf_l k

set_option maxHeartbeats 900000 in
theorem gh_descent_with_local_columns (minimum : GhUBMinimum)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f) (ult : Ultimate D)
    {w r x : K.Domain} (real : Baire_d (pairs k) w r) (xr : K.mem x r)
    {p : GhNameQueryData W} {q : GhNameQueryData Z} (c : GhHcComparison p q (ghHodIncl Z))
    (counted : ∀ a, Kh_counted_d p.ω a → p.HC a)
    (idx : Kc_index_d I p.ω p.f p.g) (choice : Rcc_d J q.ω q.R)
    {A S Y F : M.Domain} (wf : Wc_map_d q.R q.P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b q.P ↔ M.mem x y))
    (sub : M.MemberSubset A q.R) (seed : Seed (M := M) A q.R S)
    (sy : M.mem S Y) (ready : GhReadyAt (M := M) S Y sy)
    (law : DefinedOn (M := M) Y x.val.val)
    (columns : H.mem p.ω d.X → M.MemberSubset q.R Y →
      ∀ U G B, Wc_map_d p.R p.P U G → H.mem B U → H.MemberSubset B p.R →
        LocalUBAt W d p.ω p.R B) :
    CodedWitness W d D w r x := by
  have up := cut_baire_up W d D real
  have eqw := p.real.1.eq_l W.1 up.1
  have real' : Baire_d I w.val p.R := eqw ▸ p.real
  have eqr := baire_unique_l I W.1 real' up
  have all : M.MemberSubset q.R Y := by
    obtain ⟨a,pa,tc⟩ := seed
    exact wf.transitive q.R (wf.transitive S sy q.R
      (tc.1 a tc.2.1 q.R ((pa q.R).mpr (.inr rfl))))
  obtain ⟨U,G,low,_,od,B,T,sb,st,tu,rd⟩ := gh_selected_descent Z c counted idx choice
    (x := x.val) (eqr.symm ▸ xr) wf edge sub seed sy ready law
  have bu : H.mem B U := by
    obtain ⟨a,pa,tc⟩ := st
    exact low.transitive T tu B (tc.1 a tc.2.1 B ((pa B).mpr (.inl rfl)))
  have ub := columns (eqw.symm ▸ w.property) all U G B low bu sb
  have cert : LocalUBAt W d w.val r.val B := eqw ▸ eqr ▸ ub
  have small := gh_count_submodel (V := H) (N := K) count Subtype.val (fun _ _ h => Subtype.ext h)
  refine gh_coded_witness W d D (B := B) (T := T) (f := G) real (eqr ▸ sb) cert (eqr ▸ st)
    (eqr ▸ fn0_function_l (ZF.modelsKP W) low.function) (eqr ▸ low.onto)
    low.transitive tu rd od ?_
  intro b r' t eb er _ u
  obtain rfl : r' = r := Subtype.ext er
  subst B
  exact minimum K k small ult.woodins real (fun z hz => (show H.MemberSubset b.val r'.val from
    eqr ▸ sb) z.val hz) (cut_ub_local W d D cert) u

set_option maxHeartbeats 900000 in
theorem gh_measured_descent (minimum : GhUBMinimum)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f) (ult : Ultimate D)
    {w r x : K.Domain} (real : Baire_d (pairs k) w r) (xr : K.mem x r)
    {p : GhNameQueryData W} {q : GhNameQueryData Z} (c : GhHcComparison p q (ghHodIncl Z))
    (counted : ∀ a, Kh_counted_d p.ω a → p.HC a)
    (idx : Kc_index_d I p.ω p.f p.g) (choice : Rcc_d J q.ω q.R)
    {A S Y F : M.Domain} (wf : Wc_map_d q.R q.P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b q.P ↔ M.mem x y))
    (sub : M.MemberSubset A q.R) (seed : Seed (M := M) A q.R S)
    (sy : M.mem S Y) (ready : GhReadyAt (M := M) S Y sy)
    (law : DefinedOn (M := M) Y x.val.val)
    (systems : ∀ b, H.mem b p.R → GhNegativeSystems Z d p.ω (GhColumnQuery Z q.ω q.R q.P b.val)) :
    CodedWitness W d D w r x := by
  apply gh_descent_with_local_columns Z d k minimum count ult real xr c counted idx choice
    wf edge sub seed sy ready law
  intro wd all U G B low bu sb
  exact gh_column_ub Z d k count c wd counted idx choice all wf edge low bu sb systems

#print axioms gh_descent_with_local_columns
#print axioms gh_measured_descent
end UltimateL.Intro.RankMarker
