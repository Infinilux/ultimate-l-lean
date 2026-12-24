import UltimateL_WoodinGHLarsonLowExact
import UltimateL_WoodinGHLarsonActualArithmeticBridge
import UltimateL_WoodinGHLarsonDecodedFibreValid

/-! Actual positive arithmetic atlas and the original exact payoff. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_actual_degree_atlas_positive
    {w S R D G E A₀ ξ ν Words T H L F r : M.Domain}
    (real : Baire_d J w R) (degrees : GhSDegrees S R D)
    (good : ∀ d, M.mem d G → M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d ∧
      ∃ x, M.mem x d ∧ M.mem x E)
    (base : Seed (M:=M) S S A₀)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (source : GhLarsonBooleanSource Z w R E ν Words T H L F r)
    (fields : La_d A₀ Words ∧ La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r) :
    ∃ VSpace PSpace QSpace BSpace TSpace ESpace WSpace V PL QL BL TL EL VW,
      GhLarsonActualDegreeAtlas Z w S R G E VSpace PSpace QSpace BSpace TSpace ESpace WSpace V PL QL BL TL EL VW ∧
      (∀ d A P Q B τ, M.mem d G →
        Rd_entry_d d A V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
        Rd_entry_d d B BL → Rd_entry_d d τ TL →
        GhLarsonGenericStructure Z w A P Q B τ ∧ GhLarsonDigitSeparation w P Q τ ∧
        ∃ p, M.mem p P) := by
  have good₀ d (dg : M.mem d G) :
    M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d := ⟨(good d dg).1,(good d dg).2.1⟩
  obtain ⟨_,Code,VSpace,PSpace,QSpace,BSpace,TSpace,ESpace,V,PL,QL,BL,TL,EL,_,
    code,vf,pf,qf,bf,tf,ef,pack⟩ := gh_larson_collect_atlas_on_good_arithmetic Z real
      degrees good₀ base oξ sξ source.ordinal source.nodes fields.2
  obtain ⟨WSpace,VW,wf,wide⟩ := gh_larson_collect_good_omega_two Z real.1 degrees good₀
  refine ⟨VSpace,PSpace,QSpace,BSpace,TSpace,ESpace,WSpace,V,PL,QL,BL,TL,EL,VW,
    ⟨vf.1,pf.1,qf.1,bf.1,tf.1,ef.1,wf,wide,?_⟩,?_⟩
  · intro d A P Q B τ ep δ da dp dq db dt de dw
    obtain ⟨t,dc,p⟩ := pack _ _ _ _ _ _ _ da dp dq db dt de
    obtain ⟨dg,wide⟩ := (wide d δ).mp dw
    obtain ⟨x,xr,dx⟩ := (degrees d).mp (good d dg).1
    exact gh_larson_read_numbered_degree Z real source base fields xr dx ((code d t).mp dc).2 wide p

  · intro d A P Q B τ dg da dp dq db dt
    obtain ⟨ep,_,de⟩ := ef.1.2.1 d dg
    obtain ⟨t,dc,p⟩ := pack _ _ _ _ _ _ _ da dp dq db dt de
    obtain ⟨x,xr,dx⟩ := (degrees d).mp (good₀ d dg).1
    exact gh_larson_read_numbered_degree_exact Z real source base fields xr dx
      (good d dg).2.2 ((code d t).mp dc).2 p

set_option maxHeartbeats 3000000 in
theorem gh_larson_exact_of_actual_low_product
    {w S R D U E θ A₀ ξ ν Words T H L F r κ z W V Hwide δwide qwide : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (base : Seed (M:=M) S S A₀)
    (source : GhLarsonBooleanSource Z w R E ν Words T H L F r)
    (fields : La_d A₀ Words ∧ La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r)
    (ad : AD_d J)
    (product : GhLarsonOmegaTwoProduct Z w S R D U κ z W V Hwide δwide qwide)
    (inf : M.IsInfiniteCardinal J w θ) (low : M.mem δwide θ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) :
    ∃ X Hs O Runs Pay Exact P Q B τ,
      GhLarsonStrongCodeOutput Z w X Hs O Runs Pay P Q B τ E ∧
      M.mem X θ ∧ GhLarsonGenericStructure Z w X P Q B τ ∧
      GhLarsonDigitSeparation w P Q τ ∧
      (∀ y, M.mem y Exact ↔ M.mem y Runs ∧ GhLarsonExactRun w P Q B τ E y) ∧
      ¬ ∃ σ, GhOrdinalWin (M:=M) false w X Hs O Runs Exact σ := by
  obtain ⟨G,gu,good⟩ := gh_larson_actual_positive_arithmetic_cone Z real ad dc degrees mu ultra oξ sξ ne
  obtain ⟨_,_,_,_,_,_,_,AV,PL,QL,BL,TL,EL,Vgood,chart,chartValid⟩ :=
    gh_larson_actual_degree_atlas_positive Z real degrees good base oξ sξ source fields
  obtain ⟨U',V',H',q',trace,ultra',cc',vr,wideBounds,fam',wide',_⟩ :=
    gh_var_addresses_on_large Z real.1 ultra cc gu product.bounds product.family product.ordinal
  have one d a (row : Rd_entry_d d a Vgood) : Rd_entry_d d a V' := by
    obtain ⟨dg,v⟩ := (chart.wide d a).mp row
    have dd := (good d dg).1
    obtain ⟨x,xr,dx⟩ := (degrees d).mp dd
    obtain ⟨A,seed⟩ := seed_exists Z S x
    exact (vr.2 d a).mpr ⟨dg,(product.values d a).mpr ⟨dd,
      gh_larson_good_omega_two_is_omega_two Z real.1 xr dx seed v⟩⟩
  have data d A (da : Rd_entry_d d A AV) :
      ∃ a, Rd_entry_d d a V' ∧ M.IsOrdinal A ∧ M.MemberSubset A a ∧ (∃ x, M.mem x A) := by
    obtain ⟨a,_,dw⟩ := chart.wf.2.1 d (chart.av.bound_l da).1
    exact ⟨a,one d a dw,chart.narrow Z da dw⟩
  have bounds : GhVarAddressBound (M:=M) G _ AV κ z :=
    ⟨chart.av,wideBounds.zeroBound,fun d A da => by
      obtain ⟨a,da',_,sub,_⟩ := data d A da
      exact fun x xa => wideBounds.bound d a da' x (sub x xa),
      fun d A da => by
        obtain ⟨_,_,ord,_,nz⟩ := data d A da
        exact ord.empty_mem_of_nonempty K nz product.zero⟩
  have countable d (_ : M.mem d G) A (da : Rd_entry_d d A AV) :
      ∃ e, Fn0_d w A e ∧ M.IsSetSurjectiveOnto J e w A := by
    have ord := chart.ords Z da
    obtain ⟨a,da',_,sub,nz⟩ := data d A da
    obtain ⟨oa,ak⟩ := product.small d a ((vr.2 d a).mp da').2
    have Aκ : M.mem A κ := by
      rcases KP.ordinal_trichotomy_l K ord oa with rfl | lt | gt
      · exact ak
      · exact product.hartogs.1.transitive _ ak _ lt
      · exact (KP.mem_irrefl_d K a (sub a gt)).elim
    exact gh_larson_countable_nonempty_onto Z nz ((product.hartogs.2 A ord).mp Aκ)
  refine gh_larson_numbered_family_low_exact Z real dc ultra' cc' product.hartogs.1 bounds
    (fun _ _ da => chart.ords Z da) chart.pf chart.qf chart.bf chart.tf
    ((trace G).mpr ⟨gu,fun _ h => h⟩) countable
    (fun _ _ _ _ _ _ _ da dp dq db dt => chart.localRows Z da dp dq db dt)
    (fun d dg _ _ _ _ _ da dp dq db dt => chartValid d _ _ _ _ _ dg da dp dq db dt)
    (fun x xf xe => chart.points Z mu ultra.1.base_l gu trace bounds.bound
      ((real.2 x).mpr (fn0_function_l K xf)) xe)
    wideBounds.functions (fun _ h => h) ?_ fam' wide' inf low
  intro d _ A a da dw
  obtain ⟨a',dw',_,sub,_⟩ := data d A da
  exact ((fn0_function_l K wideBounds.functions).1.2 d a' a dw' dw) ▸ sub

theorem gh_larson_direct_row_exact_of_low_product
    {w R D U E θ S A₀ ξ δ Words T H L F q κ z W V Hwide δwide qwide : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (base : Seed (M:=M) S S A₀)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (ord : M.IsOrdinal δ) (wd : M.mem w δ) (words : Fseq_space_d J w w Words)
    (row : GhLocalBooleanRow (M:=M) δ Words T H L F q)
    (fields : La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ q)
    (read : ∀ x, M.mem x R → (M.mem x E ↔ GhBooleanRowHit Z T H L F q x w))
    (product : GhLarsonOmegaTwoProduct Z w S R D U κ z W V Hwide δwide qwide)
    (inf : M.IsInfiniteCardinal J w θ) (low : M.mem δwide θ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) :
    ∃ X Hs O Runs Pay Exact P Q B τ,
      GhLarsonStrongCodeOutput Z w X Hs O Runs Pay P Q B τ E ∧
      M.mem X θ ∧ GhLarsonGenericStructure Z w X P Q B τ ∧
      GhLarsonDigitSeparation w P Q τ ∧
      (∀ y, M.mem y Exact ↔ M.mem y Runs ∧ GhLarsonExactRun w P Q B τ E y) ∧
      ¬ ∃ σ, GhOrdinalWin (M:=M) false w X Hs O Runs Exact σ := by
  obtain ⟨ν,U₀,C,A,B,r,src,available⟩ :=
    gh_larson_native_source_of_direct_row Z real.1 base ord wd words row fields read
  exact gh_larson_exact_of_actual_low_product Z real dc degrees mu ultra cc oξ sξ base
    src available ad product inf low ne

#print axioms gh_larson_actual_degree_atlas_positive
#print axioms gh_larson_exact_of_actual_low_product
#print axioms gh_larson_direct_row_exact_of_low_product
end UltimateL.Intro.RankMarker
