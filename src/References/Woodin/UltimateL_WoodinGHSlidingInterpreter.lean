import UltimateL_WoodinGHSlidingPrograms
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


variable (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β X)
    (real : Baire_d J w R) (rx : M.mem R X)


include lim tr lev real rx in
set_option maxHeartbeats 2300000 in
theorem gh_sliding_interpreter
    (tags : GhTags (M:=M) R a b t u)
    (ox : M.mem θ X) (fx : M.mem F X) (px : M.mem P X) :
    ∃ U, M.mem U X ∧ GhPrograms Z w R θ F P a b t u U := by
  have tx' := ja_transitive_l S P₀ tr lev.2
  have ax := tx' R rx a tags.ar
  have bx := tx' R rx b tags.br
  have tx := tx' R rx t tags.tr
  have ux := tx' R rx u tags.ur
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wx,_⟩ := gh_rud_closed_real_core Z real rud rx
  obtain ⟨l,h,lx,hx,clock⟩ := gh_sliding_clock Z tr lev real rx
  obtain ⟨Q,qx,prod⟩ := gh_club_product Z rud rx rx
  let ψ : Delta0BinarySchema 5 := {
    code := closedₛ ghFixedEmit_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ ghFixedEmit_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,l,h,a].get i,fun _ => w⟩
  obtain ⟨D,dx,cut⟩ := gh_sliding_relation Z lim tr lev ψ ρ rx rx
    (Fin.cases wx (Fin.cases rx (Fin.cases lx (Fin.cases hx (Fin.cases ax (fun i => i.elim0))))))
  have emit p y : Rd_entry_d p y D ↔ M.mem p R ∧ M.mem y R ∧
      GhFixedEmit w R l h a p y := by
    rw [cut]
    simp only [schema_eval,ψ,ghFixedEmit_sat_l Z.1]
    rfl
  let φ : Delta0BinarySchema 12 := {
    code := closedₛ ghFixedGo_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 1) .newest
    delta0 := deltaₛ ghFixedGo_delta .. }
  let ρ : Env M 12 := ⟨fun i => [w,R,l,h,Q,θ,F,P,a,b,t,u].get i,fun _ => w⟩
  obtain ⟨E,ex,cut⟩ := gh_sliding_relation Z lim tr lev φ ρ rx rx
    (Fin.cases wx (Fin.cases rx (Fin.cases lx (Fin.cases hx (Fin.cases qx (Fin.cases ox (Fin.cases fx (Fin.cases px (Fin.cases ax (Fin.cases bx (Fin.cases tx (Fin.cases ux (fun i => i.elim0)))))))))))))
  have go p q : Rd_entry_d p q E ↔ M.mem p R ∧ M.mem q R ∧
      GhFixedGo w R l h Q θ F P a b t u p q := by
    rw [cut]
    simp only [schema_eval,φ,ghFixedGo_sat_l Z.1]
    rfl
  obtain ⟨U,inside,rows⟩ := gh_sliding_program_rows Z lim tr lev real rx dx ex
  refine ⟨U,inside,fun p y pr yr => (rows p y pr yr).trans (or_congr ?_ ?_)⟩
  · rw [emit,and_iff_right pr,and_iff_right yr]
    exact gh_fixed_emit Z real clock tags.ar pr yr
  · refine exists_congr fun q => and_congr_right fun qr => and_congr ?_ Iff.rfl
    rw [go,and_iff_right pr,and_iff_right qr]
    exact gh_fixed_go Z real clock prod tags pr qr


include lim tr lev real rx in
theorem gh_sliding_moschovakis (ad : AD_d J) (ord : M.IsOrdinal θ)
    (ox : M.mem θ X) (fx : M.mem F X)
    (fn : ∀ x i j, Rd_entry_d x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F) :
    ∃ U, M.mem U X ∧ ∀ A, (∀ i, M.mem i θ →
      ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F) → GhCoverGoal (M:=M) R θ F U A := by
  obtain ⟨P,px,resp⟩ := gh_sliding_responses Z lim tr lev real rx
  obtain ⟨a,b,t,u,tags⟩ := gh_tags Z real
  obtain ⟨U,ux,prog⟩ := gh_sliding_interpreter Z lim tr lev real rx tags ox fx px
  have ops := gh_program_ops Z real tags resp prog ord fn surj
  exact ⟨U,ux,fun _ hit => gh_cover_of_ops Z real ord ops hit ad⟩

include lim tr lev real rx in
theorem gh_sliding_norm (ox : M.mem θ X) (fx : M.mem F X) :
    ∃ G, M.mem G X ∧ ∀ r i, Rd_entry_d r i G ↔
      M.mem r R ∧ M.mem i θ ∧
      ∃ x, M.mem x R ∧ ∃ y, M.mem y R ∧
        GhSplit Z w r x y ∧ Rd_entry_d x i F := by
  obtain ⟨l,h,lx,hx,clock⟩ := gh_sliding_clock Z tr lev real rx
  obtain ⟨_,_,wx,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rx
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ ghFixedNorm_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ ghFixedNorm_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,l,h,F].get i,fun _ => w⟩
  obtain ⟨G,gx,cut⟩ := gh_sliding_relation Z lim tr lev φ ρ rx ox
    (Fin.cases wx (Fin.cases rx (Fin.cases lx (Fin.cases hx (Fin.cases fx (fun i => i.elim0))))))
  have read r i : Rd_entry_d r i G ↔ M.mem r R ∧ M.mem i θ ∧
      GhFixedNorm w R l h F r i := by
    rw [cut]
    simp only [schema_eval,φ,ghFixedNorm_sat_l Z.1]
    rfl
  refine ⟨G,gx,fun r i => (read r i).trans (and_congr_right fun rr =>
    and_congr_right fun _ => ?_)⟩
  exact exists_congr fun _ => and_congr_right fun xr =>
    exists_congr fun _ => and_congr_right fun yr =>
      and_congr (gh_fixed_split Z real clock rr xr yr) Iff.rfl


#print axioms gh_sliding_interpreter
#print axioms gh_sliding_moschovakis
#print axioms gh_sliding_norm
end UltimateL.Intro.RankMarker
