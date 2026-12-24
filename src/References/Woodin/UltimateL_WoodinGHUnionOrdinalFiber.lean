import UltimateL_WoodinGHUnionCountReduction

/-! In a trace counterexample an entire nonempty fiber of genuine ordinal
names in HOD fails with common indices. The ordinal of that very fiber
bounds the HOD omega-ones of the small seeds. This leaves a choice of
the *name* on which to prove the fixed test, without changing its graph
predicate or transferring a witness between two different names. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "H₁" => hod_model_l Z
local_alias "W₁" => ZFC.models_zf_l (hod_zfc Z)
local_alias "J₁" => kp_pair_l (ZF.modelsKP W₁)
variable {w R θ I x f g U δ : M.Domain}

set_option maxHeartbeats 2200000 in
/-- The name here includes the actual collapse. In particular no default
rank of a malformed code can serve as a witness of nonemptiness. -/
theorem gh_union_omitted_name_fiber (idx : Kc_index_d J w f g)
    (many : GhUnionManyGaps Z w R θ I f g) :
    ∃ v r z p q κ i : H₁.Domain, v.val = w ∧ Baire_d J₁ v r ∧
      (∀ t, ¬ H₁.mem t z) ∧ H₁.mem z v ∧ Kc_index_d J₁ v p q ∧ p.val = f ∧ q.val = g ∧
      H₁.IsHartogsNumber J₁ κ v ∧ H₁.mem i κ ∧
      (∃ y, H₁.mem y r ∧ GhOrdName (M:=H₁) v z p q y i) ∧
      ∀ y, H₁.mem y r → GhOrdName (M:=H₁) v z p q y i → GhIndexedGap Z w R θ I y.val f g := by
  obtain ⟨v,r,D,rfl,lo,dr,small,fail⟩ := many
  obtain ⟨z,zero,zv⟩ := lo.1.1.1
  obtain ⟨p,q,pair⟩ := kc_index_exists_l W₁ lo.1
  let j := ghHodIncl Z
  obtain ⟨fp,gq⟩ := gh_index_unique Z idx (pair.image_l W₁ Z j.map j.inj j.full lo.1)
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber W₁ J₁ v
  obtain ⟨F,fn,_,law⟩ := gh_countable_ordinal_norm W₁ lo zero zv pair hart
  obtain ⟨i,ik,miss⟩ := gh_union_count_omits W₁ lo hart fn dr small
  have oi := hart.1.mem ik
  obtain ⟨y,yr,name⟩ := gh_union_ordinal_name_up W₁ lo pair zero W₁
    (FullMap.identity H₁) lo oi ((hart.2 i oi).mp ik)
  refine ⟨v,r,z,p,q,κ,i,rfl,lo,zero,zv,pair,fp.symm,gq.symm,hart,ik,⟨y,yr,name⟩,?_⟩
  intro b br code
  exact fail b br fun bd => miss b bd ((law b i).mpr ⟨br,Or.inl code⟩)

def GhUnionSeedBoundAt (R δ i : M.Domain) : Prop :=
  ∀ B S, M.MemberSubset B R → ∀ t : Seed (M:=M) B R S, ∀ β, ThetaAt Z t β →
    M.MemberSubset β δ →
    let W := la_model_zf_l S Z t.transitive
    let L := hod_model_l W
    let E := ZFC.models_zf_l (hod_zfc W)
    ∀ u a : L.Domain, L.IsOmega u → L.IsHartogsNumber (kp_pair_l (ZF.modelsKP E)) a u →
      M.MemberSubset a.val.val i

set_option maxHeartbeats 2600000 in
theorem gh_union_failed_fiber_bound (gap : GhIndexedGap Z w R θ I x f g)
    (un : GhSCSUniverse Z w R f g U) (height : GhUnionHeight (M:=M) U δ)
    (card : M.IsCardinal J δ) {v r z p q i : H₁.Domain} (lo : Baire_d J₁ v r)
    (zero : ∀ t, ¬ H₁.mem t z) (pair : Kc_index_d J₁ v p q) (oi : H₁.IsOrdinal i)
    (fail : ∀ y, H₁.mem y r → GhOrdName (M:=H₁) v z p q y i → GhIndexedGap Z w R θ I y.val f g) :
    GhUnionSeedBoundAt Z R δ i.val := by
  intro B S br t β th le W L E u a hu ha
  obtain ⟨e,_,im⟩ := gh_union_hod_inclusion Z t br gap
  have oa := image_ordinal_l e.map e.inj e.full E.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP W₁)) ha.1
  have cut : H₁.MemberSubset (e.map a) i := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP W₁) oa oi with eq|lt|gt
    · exact fun _ h => eq ▸ h
    · exact oi.transitive.memberSubset lt
    obtain ⟨b,ba,rfl⟩ := (e.full a i).mp gt
    obtain ⟨s,hs⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP E)) E hu
    have ob := ha.1.mem ba
    obtain ⟨y,ys,name⟩ := gh_union_ordinal_name_up W₁ lo pair zero E e hs ob ((ha.2 b ob).mp ba)
    have bad := fail (e.map y) (real_image W₁ e.inj e.full E hs lo ys) name
    exact (gh_union_point_excludes_small_seed Z bad br t
      ((gh_union_seed_theta_iff Z gap.real gap.idx gap.ad gap.dc gap.theta un height card t th).mp le)
      ⟨y.val,(im y).symm,hod_od_l y.property⟩).elim
  intro d da
  have de : M.mem d (e.map a).val := (im a).symm ▸ da
  obtain ⟨b,ba,rfl⟩ := ((ghHodIncl Z).full (e.map a) d).mp de
  exact cut b ba

/-- A sufficient local reflection problem. Only one genuine HOD name
of the specified ordinal needs a two-tree solution. The existential
graph is tested at that same name, with the original pairing indices. -/
def GhUnionOrdinalBasis (w R δ : M.Domain) : Prop :=
  ∀ v r z p q κ i : H₁.Domain, v.val = w → Baire_d J₁ v r →
    (∀ t, ¬ H₁.mem t z) → H₁.mem z v → Kc_index_d J₁ v p q →
    H₁.IsHartogsNumber J₁ κ v → H₁.mem i κ → GhUnionSeedBoundAt Z R δ i.val →
    (∀ y, H₁.mem y r → GhOrdName (M:=H₁) v z p q y i →
      ∃ E, M.MemberSubset E R ∧ GhFixedGoal y.val p.val q.val E R) →
    ∃ y, H₁.mem y r ∧ GhOrdName (M:=H₁) v z p q y i ∧
      ∃ E, GhFixedGoal y.val p.val q.val E R ∧ GhTwoSuslin Z w R E

set_option maxHeartbeats 2800000 in
theorem gh_union_separation_of_ordinal_basis
    (basis : GhTraced fun {L} W R => ∀ w f g U δ, Baire_d (kp_pair_l (ZF.modelsKP W)) w R →
      Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g →
      GhSCSUniverse W w R f g U → GhUnionHeight (M:=L) U δ → GhUnionOrdinalBasis W w R δ) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_union_separation_of_no_many_gaps
  rintro ⟨V,C,cnt,tr,u,w,R,A,S,real,sub,ub,t,v,θ,I,x,f,g,_,gap,many⟩
  let B := la_model_zf_l S (ZFC.models_zf_l C) t.transitive
  obtain ⟨U,un⟩ := gh_parameter_universe B gap.real gap.idx
  obtain ⟨δ,ht,card,_,_⟩ := gh_union_height B gap.real gap.idx gap.ad gap.dc gap.theta un
  obtain ⟨a,r,z,p,q,κ,i,eq,lo,zero,za,pair,rfl,rfl,hart,ik,_,fail⟩ :=
    gh_union_omitted_name_fiber B gap.idx many
  have bound := gh_union_failed_fiber_bound B gap un ht card lo zero pair (hart.1.mem ik) fail
  obtain ⟨y,yr,name,E,ok,two⟩ := basis V C cnt u.woodins tr real sub ub t
    v p.val q.val U δ gap.real gap.idx un ht a r z p q κ i eq lo zero za pair hart ik bound
    (fun b br code => (fail b br code).start)
  exact (fail y yr name).miss ⟨decode,decode_closed,E,ok,
    (gh_martin_two_suslin B gap.real gap.ad gap.dc gap.theta two).1⟩

#print axioms gh_union_omitted_name_fiber
#print axioms gh_union_failed_fiber_bound
#print axioms gh_union_separation_of_ordinal_basis
end UltimateL.Intro.RankMarker
