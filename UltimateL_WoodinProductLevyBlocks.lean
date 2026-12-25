import UltimateL_WoodinProductLevyCells
import UltimateL_WoodinTailGeometry

/-!
# Ordinary interval blocks automatically respect the bounded cuts

The ground graph only needs its defining union law. In particular its
component maps need not be injective, or send empty conditions to empty
conditions. We use the ordinary tail carriers (not a coded copy of the
last row), and no regularity of the endpoint.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryTailProof
universe u
variable {M : Structure.{u}}

/-- For each i, the i-th component lives in the actual interval
[α(i),α(i+1)). The relation `row i u t` may in particular be
`∃ B, Entry_d M i B blocks ∧ Entry_d M u t B`. The whole union F
itself must be a ground set; no definability of external choices of
representatives for the cut heights or for the block descriptions is
needed in this argument. -/
structure OrdinaryBlocks (Z : M.Models ZF) (w δ F : M.Domain)
    (α : M.Domain → M.Domain) (row : M.Domain → M.Domain → M.Domain → Prop) : Prop where
  bound : ∀ n, M.mem n w → M.mem (α n) δ
  mono : ∀ i n, M.mem i w → M.mem n w → M.MemberSubset i n → M.MemberSubset (α i) (α n)
  interval : ∀ i u t, M.mem i w → row i u t →
    ∃ j K₀ Q₀ S₀ K₁ Q₁ S₁ D V, M.mem j w ∧ M.SuccessorOf j i ∧
      Levy Z w (α i) K₀ Q₀ S₀ ∧ Levy Z w (α j) K₁ Q₁ S₁ ∧ OrdinaryTail K₀ Q₁ D V ∧ M.mem t D
  graph : ∀ p y, Entry_d M p y F → ∀ v, M.mem v y ↔
    ∃ i u t, M.PairMember (kp_pair_l (ZF.modelsKP Z)) i u p ∧ row i u t ∧ M.mem v t

variable (cm : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l cm
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A U P R Q S F K : M.Domain} {G : M.Domain → Prop}
variable {α : M.Domain → M.Domain} {row : M.Domain → M.Domain → M.Domain → Prop}

/-- The address of any actual cell determines on which side of every
cut its row index lies. This includes internal nonstandard n. -/
theorem block_address (hw : M.IsOmega w) (b : OrdinaryBlocks Z w δ F α row)
    {n i u t γ k x a v : M.Domain} (nw : M.mem n w) (iw : M.mem i w) (ut : row i u t)
    (cx : KPair_d M x γ k) (cv : KPair_d M v x a) (vt : M.mem v t) :
    M.mem γ (α n) ↔ M.mem i n := by
  obtain ⟨j,K₀,Q₀,S₀,K₁,Q₁,S₁,D,V,jw,succ,low,high,tail,td⟩ := b.interval i u t iw ut
  obtain ⟨tq,free⟩ := (tail.conditions t).mp td
  obtain ⟨γ',gj,k',kw,code,_⟩ := ((high.conditions t).mp tq).2 x a ⟨v,cv,vt⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cx code
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  constructor
  · intro gn
    have outside (le : M.MemberSubset n i) : False := by
      have gi := b.mono n i nw iw le γ gn
      exact free v vt ⟨x,(low.positions x).mpr ⟨γ,gi,k,kw,(prep_kpair_iff_l Z.1 I _ _ _).mpr cx⟩,a,cv⟩
    rcases ow.compare_eq_l Z.1 iw nw with eq | lt | gt
    · exact (outside (fun _ h => eq.symm ▸ h)).elim
    · exact lt
    · exact (outside ((ow.mem iw).transitive.memberSubset gt)).elim
  · intro lt
    apply b.mono j n jw nw _ γ gj
    intro h hj
    rcases (succ h).mp hj with h' | h'
    · exact (ow.mem nw).transitive i lt h h'
    · exact (Z.1.eq_of_same_members h i h').symm ▸ lt

/-- Cell truncation follows from the *unrestricted* union formula for
the dense map. No separate formula for any prefix graph is used. -/
theorem readsCut_of_blocks (hw : M.IsOmega w) (b : OrdinaryBlocks Z w δ F α row)
    (n : M.Domain) (nw : M.mem n w) : ReadsCut Z w A F n (α n) := by
  intro m mw p fp s _ cut y z py sz γ k x a cx
  constructor
  · rintro ⟨v,cv,vz⟩
    obtain ⟨i,u,t,iu,ut,vt⟩ := (b.graph s z sz v).mp vz
    obtain ⟨lt,ip⟩ := (cut.2 i u).mp iu
    have iw := (hw.isOrdinal (ZF.modelsKP Z)).transitive n nw i lt
    exact ⟨(block_address cm hw b nw iw ut cx cv vt).mpr lt,
      v,cv,(b.graph p y py v).mpr ⟨i,u,t,ip,ut,vt⟩⟩
  · rintro ⟨gn,v,cv,vy⟩
    obtain ⟨i,u,t,iu,ut,vt⟩ := (b.graph p y py v).mp vy
    have iw := (hw.isOrdinal (ZF.modelsKP Z)).transitive m mw i ((fp.domain i).mpr ⟨u,iu⟩)
    have lt := (block_address cm hw b nw iw ut cx cv vt).mp gn
    exact ⟨v,cv,(b.graph s z sz v).mpr ⟨i,u,t,(cut.2 i u).mpr ⟨lt,iu⟩,ut,vt⟩⟩

theorem readsCuts_of_blocks (hw : M.IsOmega w) (b : OrdinaryBlocks Z w δ F α row) :
    ReadsCuts Z w A δ F := by
  exact fun n nw => ⟨α n,b.bound n nw,readsCut_of_blocks cm hw b n nw⟩

theorem product_levy_rstar_of_blocks (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (fa : M.IsSetFunctionFromTo I A w U) (prod : Fp_product_d Z w A P R)
    (hi : Levy Z w δ K Q S) (dense : Dmap_d P R P Q S Q F)
    (b : OrdinaryBlocks Z w δ F α row) (gg : Generic_d M P R P G) :
    let H := Push_generic_d Q S F G
    let E := extension_l M Z Q S Q H
    Generic_d M Q S Q H ∧ Pull_generic_d M F H = G ∧
      ∃ f, Relabel Z P R Q S F G H f ∧
        (∀ x, Rp_value_d Z w A P R G x ↔ StandardRStar Z w δ Q S H (f x)) ∧
        ∃ r t X, Rp_name_d Z w A P r ∧ Nmap_d M F r t ∧
          Qval_d M P R P G r X ∧ Qval_d M Q S Q H t (f X) ∧
          ∀ y, E.mem y (f X) ↔ StandardRStar Z w δ Q S H y :=
  product_levy_rstar_of_cells cm hw od fa prod hi dense (readsCuts_of_blocks cm hw b) gg

#print axioms block_address
#print axioms readsCut_of_blocks
#print axioms readsCuts_of_blocks
#print axioms product_levy_rstar_of_blocks

end UltimateL.Intro.WeakCollapse.ProductLevy

