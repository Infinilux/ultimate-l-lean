import UltimateL_WoodinGHNumberedFlip

/-! Select between two presentations over a common ordinal by the
first digit. At the empty word the two filters necessarily coincide. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w I p d A B W s U V X Y : M.Domain} (hw : M.IsOmega w)
    (zero : ∀ i, ¬ M.mem i d) (dw : M.mem d w)
    (index : Fseq_space_d J w w I)
    (left : GhPresentation (M := M) w p I A) (right : GhPresentation (M := M) w p I B)

set_predicate GhSwitchRow / ghSwitchRow_m (d A B s U) in M :=
  ⟪(rd_entry0_sat_l(d,d,s) ∧ rd_entry0_sat_l(s,U,A)) ∨
    (¬ rd_entry0_sat_l(d,d,s) ∧ rd_entry0_sat_l(s,U,B))⟫

set_predicate GhSwitchTable / ghSwitchTable_m (I d A B W) in M :=
  ⟪(∃ C, Fn0_d(I,C,W)) ∧ ∀ s U, rd_entry0_sat_l(s,U,W) ↔ s ∈ I ∧ GhSwitchRow(d,A,B,s,U)⟫

include Z zero in
theorem gh_root_filter (xs : Rq_words_d d p X) (u : Maximal_d (ℳ := M) X U)
    (ys : Rq_words_d d p Y) (v : Maximal_d (ℳ := M) Y V) : U = V := by
  obtain rfl := Z.1.eq_of_same_members X Y fun t => (xs t).trans (ys t).symm
  have one t (tx : M.mem t X) : t = d := by
    have tf := (xs t).mp tx
    refine Z.1.eq_of_same_members t d fun i => ⟨?_,fun h => (zero i h).elim⟩
    intro it
    obtain ⟨j,jd,_⟩ := tf.1 i it
    exact (zero j jd).elim
  have le : M.MemberSubset U V := by
    intro E eu
    obtain ⟨a,ae⟩ := u.2.1 E eu
    have ax := u.1.1 E eu a ae
    exact v.1.2.2.1 X E v.1.2.1 (fun t tx => ((one a ax).trans (one t tx).symm) ▸ ae) (u.1.1 E eu)
  exact Z.1.eq_of_same_members U V fun E => ⟨le E,u.2.2 V v.1 v.2.1 le E⟩

include Z left right in
theorem gh_switch_table (d : M.Domain) : ∃ W, GhSwitchTable (M := M) I d A B W := by
  obtain ⟨_,af⟩ := left.1
  obtain ⟨_,bf⟩ := right.1
  let φ : BinarySchema 3 := ⟨closedₛ ghSwitchRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [d,A,B].get i,fun _ => d⟩
  have sat t μ : φ.denote ρ t μ ↔ GhSwitchRow d A B t μ := by
    simp only [φ,schema_read,ghSwitchRow_sat_l Z.1]
    rfl
  have total t (ti : M.mem t I) : ∃ μ, GhSwitchRow (M := M) d A B t μ := by
    by_cases hit : Rd_entry_d d d t
    · obtain ⟨μ,_,m⟩ := af.2.1 t ti
      exact ⟨μ,.inl ⟨hit,m⟩⟩
    · obtain ⟨μ,_,m⟩ := bf.2.1 t ti
      exact ⟨μ,.inr ⟨hit,m⟩⟩
  have unique t (_ : M.mem t I) μ η (a : GhSwitchRow (M := M) d A B t μ)
      (b : GhSwitchRow (M := M) d A B t η) : μ = η := by
    rcases a with ⟨h,m⟩|⟨h,m⟩ <;> rcases b with ⟨k,n⟩|⟨k,n⟩
    · exact (fn0_function_l K af).1.2 t μ η m n
    · exact (k h).elim
    · exact (h k).elim
    · exact (fn0_function_l K bf).1.2 t μ η m n
  obtain ⟨C,W,wf,r⟩ := gh_plain_table Z φ ρ _ sat total unique
  exact ⟨W,⟨C,wf⟩,r⟩

include Z in
theorem gh_switch_eq {W' : M.Domain} (a : GhSwitchTable (M := M) I d A B W)
    (b : GhSwitchTable (M := M) I d A B W') : W = W' := by
  obtain ⟨_,f⟩ := a.1
  obtain ⟨_,g⟩ := b.1
  exact (fn0_function_l K f).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K g).1.1
    fun s μ => (a.2 s μ).trans (b.2 s μ).symm

include Z hw zero dw index left right in
theorem gh_switch_prefix {n x : M.Domain} (sw : GhSwitchTable (M := M) I d A B W)
    (xf : Fn0_d w w x) (nw : M.mem n w) (sf : Fn0_d n w s) (sx : M.MemberSubset s x) :
    (Rd_entry_d d d x → (Rd_entry_d s U W ↔ Rd_entry_d s U A)) ∧
    (¬ Rd_entry_d d d x → (Rd_entry_d s U W ↔ Rd_entry_d s U B)) := by
  have si := (index s).mpr ⟨n,nw,fn0_function_l K sf⟩
  have eq := (sw.2 s U).trans (and_iff_right si)
  have up (h : Rd_entry_d d d s) : Rd_entry_d d d x :=
    h.elim fun q t => ⟨q,t.1,sx q t.2⟩
  refine ⟨fun hit => eq.trans ?_,fun miss => eq.trans ?_⟩
  · by_cases small : Rd_entry_d d d s
    · exact ⟨fun a => a.elim And.right (fun h => (h.1 small).elim),fun su => .inl ⟨small,su⟩⟩
    have dn : ¬ M.mem d n := fun h => small
      (((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx).2 d d |>.mpr ⟨h,hit⟩)
    have en : n = d := by
      rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem dw) with h|h|h
      · exact h
      · exact (zero n h).elim
      · exact (dn h).elim
    subst n
    obtain ⟨_,af⟩ := left.1
    obtain ⟨_,bf⟩ := right.1
    obtain ⟨μ,_,ma⟩ := af.2.1 s si
    obtain ⟨η,_,mb⟩ := bf.2.1 s si
    obtain ⟨_,xs,u,_⟩ := left.2.1 s d μ nw sf ma
    obtain ⟨_,ys,v,_⟩ := right.2.1 s d η nw sf mb
    obtain rfl := gh_root_filter Z zero xs u ys v
    constructor
    · rintro (⟨_,su⟩|⟨_,su⟩)
      · exact su
      · exact (fn0_function_l K bf).1.2 _ _ _ mb su ▸ ma
    · intro su
      exact .inr ⟨small,(fn0_function_l K af).1.2 _ _ _ ma su ▸ mb⟩
  · exact ⟨fun a => a.elim (fun h => (miss (up h.1)).elim) And.right,
      fun su => .inr ⟨miss ∘ up,su⟩⟩

#print axioms gh_root_filter
#print axioms gh_switch_table
#print axioms gh_switch_eq
#print axioms gh_switch_prefix
end UltimateL.Intro.RankMarker
