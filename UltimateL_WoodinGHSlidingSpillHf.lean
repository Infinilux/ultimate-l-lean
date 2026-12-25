import UltimateL_WoodinGHSlidingSpillPower
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


set_predicate GhSpillHf / ghSpillHf_m (w T E B o V r Y) in M :=
  ⟪∀ x ∈ V, x ∈ Y ↔ GhHfMark(w,T,E,B,o,r,x)⟫

theorem gh_spill_hf_delta {n} (w T E B o V r Y : Term n) :
    (ghSpillHf_m w T E B o V r Y).IsDelta0 :=
  .forallMem _ (.iff (.mem _ _) (gh_hf_mark_delta ..))

include Z in
set_option maxHeartbeats 1900000 in
/-- A genuine single-valued graph in the chosen limit layer. All
members of P are named by reals; irrelevant real names may be unused. -/
theorem gh_sliding_spill_hf
    (real : Baire_d J w R) (lz : M.IsLimitOrdinal ζ) (wz : M.mem w ζ)
    (tr : M.TransitiveSet S) (jq : Ja_d S ζ Q) (rq : M.mem R Q) (pq : M.mem P Q)
    (sub : ∀ V, V_d J w V → ∀ y, M.mem y P → M.MemberSubset y V) :
    ∃ G, M.mem G Q ∧
      (∀ y, M.mem y P → ∃ r, M.mem r R ∧ Rd_entry_d r y G) ∧
      (∀ r u v, Rd_entry_d r u G → Rd_entry_d r v G → u=v) := by
  have hw := real.1
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨d,suc,dw⟩ := hw.1.2 o ow
  have ne : o ≠ d := by
    rintro rfl
    exact KP.mem_irrefl_d K o suc.predecessor_mem
  have wq := ja_ordinal_subset_l P₀ tr lz.1 jq.2 w wz
  have oq := ja_transitive_l S P₀ tr jq.2 w wq o ow
  obtain ⟨B,jb⟩ := ja_value_exists_l S P₀ w
  have bq := ja_mem_l S P₀ wz jb jq.2
  have tb := ja_transitive_l S P₀ tr jb
  have rb := plain_jensen_limit_rud Z (hw.isLimitOrdinal K) ⟨hw.isOrdinal K,jb⟩
  have wb := ja_ordinal_subset_l P₀ tr (hw.isOrdinal K) jb
  obtain ⟨T,tq,space⟩ := gh_club_words Z hw lz tr jq wq bq rb wb
  obtain ⟨E,eq,num⟩ := gh_club_word_index Z hw lz tr jq wq bq tb rb wb tq space
  obtain ⟨V,rank⟩ := ZF.v_exists_l J Z (hw.isOrdinal K)
  have vq := gh_hf_powers Z real lz tr jq wz rq rank (show M.MemberSubset V V from fun _ => id)
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ ghSpillHf_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ gh_spill_hf_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,T,E,B,o,V].get i,fun _ => w⟩
  have params : ∀ i, M.mem (ρ.bound i) Q :=
    Fin.cases wq (Fin.cases tq (Fin.cases eq (Fin.cases bq (Fin.cases oq
      (Fin.cases vq (fun i => i.elim0))))))
  obtain ⟨G,gq,read⟩ := gh_sliding_relation Z lz tr jq φ ρ rq pq params
  have law r y : Rd_entry_d r y G ↔ M.mem r R ∧ M.mem y P ∧ GhSpillHf w T E B o V r y := by
    rw [read]
    simp only [φ,schema_eval,ghSpillHf_sat_l Z.1]
    rfl
  refine ⟨G,gq,?_,?_⟩
  · intro Y yp
    obtainₛ A,mark := ⟪k ∈ w | ∃ x ∈ Y, GhHfLabel(w,T,E,B,o,x,k)⟫
    obtain ⟨r,rf,bits⟩ := gh_hf_bits Z ow dw ne w A
    have rr := (real.2 r).mpr rf
    refine ⟨r,rr,(law r Y).mpr ⟨rr,yp,?_⟩⟩
    intro x xv
    constructor
    · intro xy
      obtain ⟨k,kw,hx⟩ := gh_hf_cover Z hw space num ow dw ne rank rb (wb o ow) xv
      exact ⟨k,kw,(bits k kw).mp ((mark k).mpr ⟨kw,x,xy,hx⟩),hx⟩
    · rintro ⟨k,kw,ko,hx⟩
      obtain ⟨_,y,yy,hy⟩ := (mark k).mp ((bits k kw).mpr ko)
      exact gh_hf_unique Z hw num hy hx ▸ yy
  · intro r u v ru rv
    obtain ⟨_,up,hu⟩ := (law r u).mp ru
    obtain ⟨_,vp,hv⟩ := (law r v).mp rv
    apply Z.1.eq_of_same_members
    intro x
    exact ⟨fun xu => (hv x (sub V rank u up x xu)).mpr ((hu x (sub V rank u up x xu)).mp xu),
      fun xv => (hu x (sub V rank v vp x xv)).mpr ((hv x (sub V rank v vp x xv)).mp xv)⟩

#print axioms gh_sliding_spill_hf
end UltimateL.Intro.RankMarker
