import UltimateL_WoodinGHSlidingLabels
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


/-- Only a partial graph on reals is needed. -/
def GhSlideListing (w R P G : M.Domain) : Prop :=
  (∀ a B D, M.mem a R → M.mem B P → M.mem D P → Rd_entry_d a B G → Rd_entry_d a D G → B = D) ∧
  ∀ Y, M.mem Y P → ∃ a, M.mem a R ∧ ∃ B, M.mem B P ∧ Rd_entry_d a B G ∧ WadgeRed (D:=M) w R Y B

def GhSlideUnbounded (R ζ F : M.Domain) : Prop :=
  (∀ x i j, M.mem x R → M.mem i ζ → M.mem j ζ → Rd_entry_d x i F → Rd_entry_d x j F → i = j) ∧
  ∀ ρ, M.mem ρ ζ → ∃ i, M.mem i ζ ∧ M.mem ρ i ∧ ∃ x, M.mem x R ∧ Rd_entry_d x i F

set_predicate GhChartListed / ghChartListed_m (w f g R P Q C H T L ζ F u) in M :=
  ⟪∃ a ∈ R, ∃ B ∈ P, kpair0_sat_l(u,a,B) ∧ ∃ x ∈ R, ∃ r ∈ R, ∃ i ∈ ζ,
    GhCodePair(w,f,g,x,r,a) ∧ rd_entry0_sat_l(x,i,F) ∧ GhChartSelected(P,Q,C,H,T,L,r,i,B)⟫

theorem gh_chart_listed_delta {n} (w f g R P Q C H T L ζ F u : Term n) :
    (ghChartListed_m w f g R P Q C H T L ζ F u).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (gh_ordinal_pair_delta ..) <|
      .conj (rd_entry0_delta_l ..) (gh_chart_selected_delta ..)

include Z in
set_option maxHeartbeats 2500000 in
/-- Construct an *internal* cofinal list of the real part given a
real-indexed cofinal list of ranks, using just one proper lower level
to name all real sets. No uniform choice of real parameters. -/
theorem gh_sliding_listing
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (ru : M.mem R U) (pu : M.mem P U) (power : GhSlidingPower (M:=M) R U P)
    (rw : RankedWadge (D:=M) w R V ν W)
    (zn : M.mem ζ ν) (cut : ∀ Y ρ, Rd_entry_d Y ρ W → (M.mem Y U ↔ M.mem ρ ζ))
    (zu : M.mem ζ U) (hu : M.mem H U) (rank : GhPrefixReads (M:=M) P W H ζ)
    (tu : M.mem T U) (lu : M.mem L U) (order : M.IsSetCodedWellOrder J L T) (cu : M.mem C U)
    (names : ∀ Y, M.mem Y P → ∃ p, M.mem p T ∧ ∃ r, M.mem r R ∧ GhLocalNameVal (M:=M) C p r Y)
    (unique : ∀ p r Y D, GhLocalNameVal (M:=M) C p r Y → GhLocalNameVal (M:=M) C p r D → Y = D)
    (fu : M.mem F U) (ub : GhSlideUnbounded (M:=M) R ζ F) :
    ∃ G, M.mem G U ∧ GhSlideListing (M:=M) w R P G := by
  have trans := ja_transitive_l S P₀ tr lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨Q,qu,prod⟩ := gh_club_product Z rud tu ru
  obtain ⟨D,du,pack⟩ := gh_club_product Z rud ru pu
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have fU := trans R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gU := trans R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  let φ : Delta0UnarySchema 12 := {
    code := closedₛ ghChartListed_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) .newest
    delta0 := deltaₛ gh_chart_listed_delta .. }
  let ρ : Env M 12 := ⟨fun i => [w,f,g,R,P,Q,C,H,T,L,ζ,F].get i,fun _ => w⟩
  have vals : ∀ i, M.mem (ρ.bound i) U := Fin.cases wu (Fin.cases fU (Fin.cases gU
    (Fin.cases ru (Fin.cases pu (Fin.cases qu (Fin.cases cu (Fin.cases hu
      (Fin.cases tu (Fin.cases lu (Fin.cases zu (Fin.cases fu (fun i => i.elim0))))))))))))
  obtain ⟨G,gu,filter⟩ := plain_jensen_limit_separation Z lim tr lev du φ ρ vals
  have law u : M.mem u G ↔ M.mem u D ∧ GhChartListed w f g R P Q C H T L ζ F u := by
    rw [filter]
    simp only [φ,schema_read,ghChartListed_sat_l Z.1]
    rfl
  have read a B (ar : M.mem a R) (bp : M.mem B P) :
      Rd_entry_d a B G ↔ ∃ x, M.mem x R ∧ ∃ r, M.mem r R ∧ ∃ i, M.mem i ζ ∧
        GhCodePair (M:=M) w f g x r a ∧ Rd_entry_d x i F ∧ GhChartSelected (M:=M) P Q C H T L r i B := by
    constructor
    · rintro ⟨u,uab,ug⟩
      obtain ⟨_,c,_,E,_,uce,h⟩ := (law u).mp ug
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M uab uce
      exact h
    · intro h
      obtain ⟨u,uab⟩ := J.total a B
      exact ⟨u,uab,(law u).mpr ⟨(pack u).mpr ⟨a,ar,B,bp,uab⟩,a,ar,B,bp,uab,h⟩⟩
  have raw y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  refine ⟨G,gu,?_,?_⟩
  · intro a B E ar bp ep ab ae
    obtain ⟨x,xr,r,rr,i,iz,xa,xi,hb⟩ := (read a B ar bp).mp ab
    obtain ⟨y,yr,s,sr,j,jz,ya,yj,he⟩ := (read a E ar ep).mp ae
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (raw _ xr) (raw _ rr) (raw _ yr) (raw _ sr) xa ya
    obtain rfl := ub.1 x i j xr iz jz xi yj
    exact gh_chart_selected_unique Z order unique bp ep hb he
  intro Y yp
  obtain ⟨yu,yr⟩ := (power Y).mp yp
  have yv := (rw.1 Y).mpr yr
  obtain ⟨j,jn,yj⟩ := rw.2.2.1.2.1 Y yv
  obtain ⟨i,iz,ji,x,xr,xi⟩ := ub.2 j ((cut Y j yj).mp yu)
  have in' := rw.2.1.transitive ζ zn i iz
  obtain ⟨Z',zv,zi⟩ := rw.2.2.2.1 i in'
  have zp := (power Z').mpr ⟨(cut Z' i zi).mpr iz,(rw.1 Z').mp zv⟩
  obtain ⟨r,rr,B,bp,hb⟩ := gh_chart_selected Z order prod names zp ((rank i iz Z' zp).mpr zi)
  obtain ⟨a,xa⟩ := gh_codePair_exists Z real.1 idx (raw _ xr) (raw _ rr)
  have ar := (real.2 a).mpr (fn0_function_l K xa.1)
  have bi := (rank i iz B bp).mp hb.1
  exact ⟨a,ar,B,bp,(read a B ar bp).mpr ⟨x,xr,r,rr,i,iz,xa,xi,hb⟩,
    ((rw.2.2.2.2 Y yv B (rw.2.2.1.bound_l bi).1 j jn i in' yj bi).mpr ji).1⟩

#print axioms gh_sliding_listing
end UltimateL.Intro.RankMarker
