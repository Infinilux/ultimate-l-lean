import ColumnReadyPackedQuotient
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1000000

include Z in
theorem vp_omega_hc {w : M.Domain} (hw : M.IsOmega w) : Kh_counted_d w w := by
  obtain ⟨W,wi⟩ := KP.exists_insert K w w
  have wt : M.TransitiveSet W := fun x xw y yx=>(wi y).mpr (.inl (((wi x).mp xw).elim
    (fun xw=>(hw.isOrdinal K).transitive x xw y yx) (fun eq=>eq ▸ yx)))
  obtain ⟨k,kf⟩ := ZF.countable_insert_l I Z hw (ZF.exists_inclusionInjection Z I (fun _ h=>h)) wi
  exact ⟨W,k,wt,(wi w).mpr (.inr rfl),fn0_of_function_l K kf.1,
    fun x _ y _ i _ xi yi=>kf.2 x y i xi yi⟩

theorem vp_natural_words_hc {w T idx : M.Domain} (hw : M.IsOmega w)
    (words : Fseq_space_d I w w T) (num : Gs_number_d I w T idx) : Kh_counted_d w T := by
  obtain ⟨C,ct,small,_,pairs⟩ := countable_pair_enclosure Z hw (hw.isOrdinal K).transitive
    (ZF.exists_inclusionInjection Z I (fun _ h=>h))
  obtain ⟨D,du⟩ := KP.exists_unionOfTwo K C T
  have dt : M.TransitiveSet D := by
    intro s sd p ps
    apply (du p).mpr
    left
    rcases (du s).mp sd with sc|st
    · exact ct s sc p ps
    · obtain ⟨n,nw,sf⟩ := (words s).mp st
      obtain ⟨a,b,pair⟩ := sf.1.1 p ps
      have ap : Rd_entry_d a b s := ⟨p,pair,ps⟩
      exact pairs p a b (hw.transitive K n nw a (sf.input_mem_of_pairMember ap)) (sf.output_mem_of_pairMember ap) pair
  have ds := ZF.countable_union_two_l I Z hw small ⟨idx,num.function⟩ du
  exact gh_counted_subset Z hw dt ds (fun s st=>(du s).mpr (.inr st))

theorem vp_ready_clock_parameters {w R S U β A T idx L H : M.Domain}
    (real : Baire_d I w R) (seed : Seed (M:=M) A R S)
    (lev : Ja_d S β U) (su : M.mem S U) (_ready : GhReadyAt S U su)
    (Hc : M.Domain) (hcU : M.mem Hc U) (hc : ∀a,M.mem a Hc↔Kh_counted_d w a)
    (clock : Turns Z w L H) (words : Fseq_space_d I w w T) (num : Gs_number_d I w T idx) :
    M.mem w U∧M.mem T U∧M.mem idx U∧M.mem L U∧M.mem H U := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev.2
  have whc := vp_omega_hc Z real.1
  have thc := vp_natural_words_hc Z real.1 words num
  have down a (hh : Kh_counted_d w a) := tr Hc hcU a ((hc a).mpr hh)
  exact ⟨down w whc,down T thc,down idx (hc_function_of_hc Z real.1 thc whc num.function.1),
    down L (hc_function_of_hc Z real.1 whc whc clock.left.1),
    down H (hc_function_of_hc Z real.1 whc whc clock.right.1)⟩
#print axioms vp_natural_words_hc
#print axioms vp_ready_clock_parameters
end UltimateL.RouteCol
