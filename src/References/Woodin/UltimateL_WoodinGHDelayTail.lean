import UltimateL_WoodinGHSingleBit
import UltimateL_SteelContinuous

/-! Prefix induction for the simultaneous Martin–Monk equations.
For two chart solutions with parameters agreeing beyond a chosen bit,
strict one-step delay forces their solution rows there to coincide.
This proves uniqueness on the tail, not the existence of charts. -/
namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing.Reduction
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Two already constructed charts correspond to the same delayed
response map above n. A one-step delay supplies the successor-prefix
agreement from agreement of the next pair of rows. -/
theorem gh_delay_tail_unique {w R L H n : M.Domain}
    (real : Baire_d I w R)
    (left : M.IsSetFunctionFromTo I L w R) (right : M.IsSetFunctionFromTo I H w R)
    (delay : ∀ i j p q x y u v, M.mem n i → M.SuccessorOf j i →
      M.mem p w → M.SuccessorOf q p → Rd_entry_d (M := M) i x L → Rd_entry_d (M := M) i y H →
      Rd_entry_d (M := M) j u L → Rd_entry_d (M := M) j v H →
      Initial (M := M) p u v → Initial (M := M) q x y) :
    ∀ i x y, M.mem n i → Rd_entry_d (M := M) i x L → Rd_entry_d (M := M) i y H → x = y := by
  have all : ∀ p, M.mem p w → ∀ i, M.mem i w → M.mem n i → ∀ x, M.mem x R → ∀ y, M.mem y R →
      Rd_entry_d (M := M) i x L → Rd_entry_d (M := M) i y H → Initial (M := M) p x y := by
    apply real.1.induction (fun p =>
      ∀ i, M.mem i w → M.mem n i → ∀ x, M.mem x R → ∀ y, M.mem y R →
        Rd_entry_d (M := M) i x L → Rd_entry_d (M := M) i y H → Initial (M := M) p x y)
    · obtainₛ C,read := ⟪p ∈ w | ∀ i ∈ w, n ∈ i → ∀ x ∈ R, ∀ y ∈ R,
        rd_entry0_sat_l(i,x,L) → rd_entry0_sat_l(i,y,H) → Initial(p,x,y)⟫
      exact ⟨C,read⟩
    · intro p empty _ _ _ _ _ _ _ _ _ k kp
      exact (empty k kp).elim
    · intro p pw ih q pq i iw ni x _ y _ ix iy
      obtain ⟨j,ij,jw⟩ := real.1.1.2 i iw
      obtain ⟨u,ur,ju⟩ := left.2.2 j jw
      obtain ⟨v,vr,jv⟩ := right.2.2 j jw
      have nj := (ij n).mpr (.inl ni)
      exact delay i j p q x y u v ni ij pw pq ix iy ju jv (ih j jw nj u ur v vr ju jv)
  intro i x y ni ix iy
  have xR := left.output_mem_of_pairMember ix
  have yR := right.output_mem_of_pairMember iy
  have xf := (real.2 x).mp xR
  have yf := (real.2 y).mp yR
  refine Fn0_d.ext_l Z.1 (fn0_of_function_l K xf) (fn0_of_function_l K yf) ?_
  intro j jw
  obtain ⟨p,jp,pw⟩ := real.1.1.2 j jw
  obtain ⟨a,_,ja⟩ := xf.2.2 j jw
  exact ⟨a,ja,all p pw i (left.input_mem_of_pairMember ix) ni x xR y yR ix iy j jp.predecessor_mem a ja⟩

/-- Given opposite colors at the toggled coordinate and a local
color-agreement implication at every preceding coordinate, the
zeroth colors must be opposite. This is native least disagreement,
not recursion indexed by standard naturals. -/
theorem gh_delay_head_agreement_impossible {w R P A L H n z a x y : M.Domain}
    (real : Baire_d I w R)
    (family : M.IsSetFunctionFromTo I A w P)
    (left : M.IsSetFunctionFromTo I L w R) (right : M.IsSetFunctionFromTo I H w R)
    (zero : ∀ b, ¬ M.mem b z)
    (za : Rd_entry_d (M := M) z a A) (zx : Rd_entry_d (M := M) z x L) (zy : Rd_entry_d (M := M) z y H)
    (different : ∀ b u v, Rd_entry_d (M := M) n b A → Rd_entry_d (M := M) n u L →
      Rd_entry_d (M := M) n v H → ¬ (M.mem u b ↔ M.mem v b))
    (step : ∀ i j b c u v u' v', M.mem i n → M.SuccessorOf j i →
      Rd_entry_d (M := M) i b A → Rd_entry_d (M := M) j c A →
      Rd_entry_d (M := M) i u L → Rd_entry_d (M := M) i v H →
      Rd_entry_d (M := M) j u' L → Rd_entry_d (M := M) j v' H →
      (M.mem u b ↔ M.mem v b) → (M.mem u' c ↔ M.mem v' c))
    (nw : M.mem n w) :
    ¬ (M.mem x a ↔ M.mem y a) := by
  intro seed
  obtainₛ Bad,read := ⟪i ∈ w | ∃ b ∈ P, ∃ u ∈ R, ∃ v ∈ R,
    rd_entry0_sat_l(i,b,A) ∧ rd_entry0_sat_l(i,u,L) ∧ rd_entry0_sat_l(i,v,H) ∧ ¬(u ∈ b ↔ v ∈ b)⟫
  obtain ⟨b,bP,nb⟩ := family.2.2 n nw
  obtain ⟨u,uR,nu⟩ := left.2.2 n nw
  obtain ⟨v,vR,nv⟩ := right.2.2 n nw
  have nBad := (read n).mpr ⟨nw,b,bP,u,uR,v,vR,nb,nu,nv,different b u v nb nu nv⟩
  obtain ⟨j,jBad,min⟩ := KP.mem_minimal_exists_d K ⟨n,nBad⟩
  obtain ⟨jw,c,_,l,_,r,_,jc,jl,jr,ne⟩ := (read j).mp jBad
  have nonzero : ∃ t, M.mem t j := by
    apply Classical.byContradiction
    intro empty
    have eq : j = z := Z.1.eq_of_same_members j z (fun t => iff_of_false (fun tj => empty ⟨t,tj⟩) (zero t))
    subst j
    exact ne (family.1.2 _ _ _ za jc ▸ left.1.2 _ _ _ zx jl ▸ right.1.2 _ _ _ zy jr ▸ seed)
  obtain ⟨i,iw,ij⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z jw nonzero
  have ord := real.1.members_areOrdinals K
  have iN : M.mem i n := by
    rcases KP.ordinal_trichotomy_l K (ord j jw) (ord n nw) with eq | jn | nj
    · exact eq ▸ ij.predecessor_mem
    · exact (ord n nw).transitive j jn i ij.predecessor_mem
    · exact (min n nBad nj).elim
  obtain ⟨d,dP,id'⟩ := family.2.2 i iw
  obtain ⟨s,sR,is⟩ := left.2.2 i iw
  obtain ⟨t,tR,it⟩ := right.2.2 i iw
  have same : M.mem s d ↔ M.mem t d := Classical.byContradiction fun no =>
    min i ((read i).mpr ⟨iw,d,dP,s,sR,t,tR,id',is,it,no⟩) ij.predecessor_mem
  exact ne (step i j d c s t l r iN ij id' jc is it jl jr same)

#print axioms gh_delay_head_agreement_impossible
#print axioms gh_delay_tail_unique
end UltimateL.Intro.Category
