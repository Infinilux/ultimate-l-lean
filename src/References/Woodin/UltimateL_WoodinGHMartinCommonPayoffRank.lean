import UltimateL_WoodinGHMartinActualChildNorm
import UltimateL_WoodinGHMartinComparisonRank
import UltimateL_WoodinGHRealProbe
import UltimateL_WoodinGHRealSplit
import UltimateL_WoodinGHConeBound

/-! All genuine payoff functions share one ordinal comparison order.
The source norm index is independent of the stem length. In particular
ranks obtained by restricting to two different child stems need not
be normalized separately and are never compared across such quotients. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Sealing.Reduction UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhMSCommonName / ghMSCommonName_m (w R k d n s σ) in M using Z, Z.1 :=
  ⟪∃ r ∈ R, ∃ p ∈ R, GhProbeKey(w,r,d,k) ∧ GhProbeKey(w,p,n,r) ∧ GhSplit(w,p,σ,s)⟫

private theorem gh_ms_common_name_exists {w R d n s σ : M.Domain}
    (real : Baire_d J w R) (dw : M.mem d w) (nw : M.mem n w) (sr : M.mem s R) (σr : M.mem σ R) :
    ∃ k, M.mem k R ∧ GhMSCommonName Z w R k d n s σ := by
  obtain ⟨p,pr,ss⟩ := gh_split_pair Z real σr sr
  obtain ⟨r,rr,pn⟩ := gh_probe_key Z real pr nw
  obtain ⟨k,kr,rd⟩ := gh_probe_key Z real rr dw
  exact ⟨k,kr,r,rr,p,pr,rd,pn,ss⟩

private theorem gh_ms_common_name_unique {w R k d n s σ d' n' s' σ' : M.Domain}
    (real : Baire_d J w R) (kr : M.mem k R)
    (a : GhMSCommonName Z w R k d n s σ) (b : GhMSCommonName Z w R k d' n' s' σ') :
    d = d' ∧ n = n' ∧ s = s' ∧ σ = σ' := by
  obtain ⟨r,rr,p,pr,rd,pn,ss⟩ := a
  obtain ⟨r',rr',p',pr',rd',pn',ss'⟩ := b
  obtain ⟨rfl,rfl⟩ := gh_probe_key_decode Z real rr rr' kr rd rd'
  obtain ⟨rfl,rfl⟩ := gh_probe_key_decode Z real pr pr' rr pn pn'
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 ss ss'
  exact ⟨rfl,rfl,rfl,rfl⟩

private set_predicate GhMSCommonRequest / ghMSCommonRequest_m (w R B k) in M using Z, Z.1 :=
  ⟪∃ d ∈ w, ∃ n ∈ w, ∃ s ∈ R, ∃ σ ∈ B, GhMSCommonName(w,R,k,d,n,s,σ)⟫

private set_predicate GhMSCommonResult / ghMSCommonResult_m (w R e B N k F) in M using Z, Z.1 :=
  ⟪∃ d ∈ w, ∃ n ∈ w, ∃ s ∈ R, ∃ σ ∈ B, ∃ V, GhMSCommonName(w,R,k,d,n,s,σ) ∧
    rd_entry0_sat_l(d,V,N) ∧ ∀ x a, rd_entry0_sat_l(x,a,F) ↔ x ∈ R ∧ GhMSValue(w,R,n,s,e,σ,V,x,a)⟫

/-- These common names are actual reals; the carrier contains exactly
profiles obtained from such names. The last field reads any given
stem and source norm in that common carrier. -/
structure GhMSCommonPayoffChart (w R e B N δ U X G : M.Domain) : Prop where
  real_names : M.MemberSubset U R
  map : M.IsSetFunctionFromTo J G U X
  surj : M.IsSetSurjectiveOnto J G U X
  values : ∀ P, M.mem P X → M.IsSetFunctionFromTo J P R δ
  actual : ∀ d n s σ V, M.mem d w → M.mem n w → M.mem s R → M.mem σ B → Rd_entry_d d V N →
    ∃ P, M.mem P X ∧ ∀ x a, Rd_entry_d x a P ↔ M.mem x R ∧ GhMSValue Z w R n s e σ V x a

set_option maxHeartbeats 2200000 in
theorem gh_ms_common_payoff_chart {w R I e A B N δ Y : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w w I) (num : M.IsSetFunctionFromTo J e I w)
    (good : ∀ σ, M.mem σ B → M.mem σ R ∧ GhMSGood (M := M) w R e A σ)
    (source : M.IsSetFunctionFromTo J N w Y)
    (norms : ∀ d V, Rd_entry_d d V N → Fn0_d A δ V) :
    ∃ U X G, GhMSCommonPayoffChart Z w R e B N δ U X G := by
  obtain ⟨Q,space⟩ := ZF.exists_functionSpace Z J R δ
  obtainₛ U,ur := ⟪k ∈ R | GhMSCommonRequest(w,R,B,k)⟫
  obtainₛ G,gf,read := ⟪k ∈ U ↦ F ∈ Q | F ∈ Q ∧ GhMSCommonResult(w,R,e,B,N,k,F)⟫ using J
  case total =>
    intro k ku
    obtain ⟨_,d,dw,n,nw,s,sr,σ,σB,key⟩ := (ur k).mp ku
    obtain ⟨V,_,dV⟩ := source.2.2 d dw
    obtain ⟨F,ff,fr⟩ := gh_martin_comparison_values Z real fs num nw
      (fn0_of_function_l K ((real.2 s).mp sr)) (norms d V dV)
      (fn0_of_function_l K ((real.2 σ).mp (good σ σB).1)) (good σ σB).2
    exact ⟨F,(space F).mpr (fn0_function_l K ff),d,dw,n,nw,s,sr,σ,σB,V,key,dV,fr⟩
  case unique =>
    rintro k ku F F' ⟨fQ,d,_,n,_,s,_,σ,_,V,key,dV,fr⟩ ⟨f'Q,d',_,n',_,s',_,σ',_,V',key',d'V',fr'⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := gh_ms_common_name_unique Z real ((ur k).mp ku).1 key key'
    obtain rfl := source.1.2 _ _ _ dV d'V'
    exact ((space F).mp fQ).1.1.eq_of_pairMember_iff Z.1 ((space F').mp f'Q).1.1
      (fun x a => (fr x a).trans (fr' x a).symm)
  obtain ⟨X,ran⟩ := ZF.exists_range_of_setFunction Z J gf.1 gf.2.1
  refine ⟨U,X,G,fun k ku => ((ur k).mp ku).1,⟨gf.1,gf.2.1,?_⟩,?_ ,?_ ,?_⟩
  · intro k ku
    obtain ⟨F,_,kF⟩ := gf.2.2 k ku
    exact ⟨F,(ran F).mpr ⟨k,kF⟩,kF⟩
  · intro F fx
    obtain ⟨k,kF⟩ := (ran F).mp fx
    exact ⟨k,gf.input_mem_of_pairMember kF,kF⟩
  · intro F fx
    obtain ⟨k,kF⟩ := (ran F).mp fx
    exact (space F).mp (gf.output_mem_of_pairMember kF)
  · intro d n s σ V dw nw sr σB dV
    obtain ⟨k,kr,key⟩ := gh_ms_common_name_exists Z real dw nw sr (good σ σB).1
    obtain ⟨F,_,kF⟩ := gf.2.2 k ((ur k).mpr ⟨kr,d,dw,n,nw,s,sr,σ,σB,key⟩)
    obtain ⟨_,_,d',_,n',_,s',_,σ',_,V',key',d'V',fr⟩ := (read k F).mp kF
    obtain ⟨rfl,rfl,rfl,rfl⟩ := gh_ms_common_name_unique Z real kr key key'
    obtain rfl := source.1.2 _ _ _ d'V' dV
    exact ⟨F,(ran F).mpr ⟨k,kF⟩,fr⟩

/- The single shared ordinal alphabet is below Θ: first compose the
rank with the common real naming chart, then use that Θ is not a
surjective image of the reals. -/
set_option maxHeartbeats 1400000 in
theorem gh_ms_common_payoff_rank {w R I e A B N δ Y θ : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w w I) (num : M.IsSetFunctionFromTo J e I w)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (ord : M.IsOrdinal δ)
    (good : ∀ σ, M.mem σ B → M.mem σ R ∧ GhMSGood (M := M) w R e A σ)
    (source : M.IsSetFunctionFromTo J N w Y)
    (norms : ∀ d V, Rd_entry_d d V N → Fn0_d A δ V) :
    ∃ U X G η F, GhMSCommonPayoffChart Z w R e B N δ U X G ∧
      M.mem η θ ∧ M.IsOrdinal η ∧ M.IsSetFunctionFromTo J F X η ∧ M.IsSetSurjectiveOnto J F X η ∧
      ∀ P Q a b, Rd_entry_d P a F → Rd_entry_d Q b F → (GhMSCompare Z w R P Q ↔ a = b ∨ M.mem a b) := by
  obtain ⟨U,X,G,chart⟩ := gh_ms_common_payoff_chart Z real fs num good source norms
  obtain ⟨η,F,oη,ff,onto,law⟩ := gh_ms_comparison_rank Z real ad dc ord chart.values
  obtainₛ H,hf,h := ⟪F ∘ G⟫ via chart.map,ff
  have small : M.mem η θ := by
    apply Classical.byContradiction
    intro no
    have incl : M.MemberSubset θ η := by
      rcases KP.ordinal_trichotomy_l K th.1 oη with eq|lt|gt
      · exact eq ▸ fun _ x => x
      · exact oη.transitive.memberSubset lt
      · exact (no gt).elim
    refine gh_no_real_hit Z th (D := H) (fun a at' => ?_) (fun r a b => hf.1.2 r a b)
    obtain ⟨P,px,pa⟩ := onto a (incl a at')
    obtain ⟨k,ku,kP⟩ := chart.surj P px
    exact ⟨k,chart.real_names k ku,(h k a).mpr ⟨ku,P,kP,pa⟩⟩
  exact ⟨U,X,G,η,F,chart,small,oη,ff,onto,law⟩

#print axioms gh_ms_common_payoff_chart
#print axioms gh_ms_common_payoff_rank
end UltimateL.Intro.RankMarker
