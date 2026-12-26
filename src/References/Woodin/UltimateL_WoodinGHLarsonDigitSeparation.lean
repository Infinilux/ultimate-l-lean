import UltimateL_WoodinGHLarsonLocalForcingShape
import UltimateL_WoodinGHLarsonNumberedGenericShape

/-! In the actual partition forcing, absent positive name bits have
a strengthening with an opposing digit. This is the distinction
between merely listing name entries and really deciding the digit. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhLarsonDigitSeparation (w P Q τ : M.Domain) : Prop :=
  ∀ p n m, M.mem p P → M.mem n w → M.mem m w → ¬ GhLarsonNamePair τ p n m →
    ∃ r, M.mem r P ∧ Rd_entry_d r p Q ∧ ∃ m', M.mem m' w ∧ m' ≠ m ∧ GhLarsonNamePair τ r n m'

include Z in
theorem gh_larson_partition_digit_separation
    {w X T H L F S U P Q B τ : M.Domain}
    (isω : M.IsOmega w) (fam : GhLarsonLocalFamily Z w X T H L F S)
    (code : GhLarsonPartitionForcing Z w X S U P Q B)
    (name : ∀ p n m, GhLarsonNamePair τ p n m ↔ GhLarsonDecidesDigit P w p n m) :
    GhLarsonDigitSeparation w P Q τ := by
  intro p n m pp nw mw no
  have ex : ∃ x, M.mem x p ∧ ¬Rd_entry_d n m x := Classical.byContradiction
    (fun h => no ((name p n m).mpr ⟨pp,nw,mw,fun x xp => Classical.byContradiction
      (fun no => h ⟨x,xp,no⟩)⟩))
  obtain ⟨x,xp,nmx⟩ := ex
  obtain ⟨pX,_⟩ := gh_larson_partition_forcing_condition Z code pp
  obtain ⟨Parts,ps,digits⟩ := fam.digit n nw
  have part := fam.parts Parts ps
  obtain ⟨c,cs,xc⟩ := part.cover x (pX x xp)
  obtain ⟨nc,b,bw,hc⟩ := (digits c).mp cs
  have neq : b ≠ m := fun e => nmx (e ▸ ((hc x).mp xc).2)
  have cu := (code.generators c).mpr ⟨Parts,ps,cs⟩
  have cP := gh_larson_partition_forcing_generator Z code isω cu (part.block c cs).1 nc
  obtain ⟨r,rP,read⟩ := gh_larson_partition_forcing_inter Z code isω pp cP ⟨x,xp,xc⟩
  have rp := (code.order r p).mpr ⟨rP,pp,fun y yr => ((read y).mp yr).1⟩
  exact ⟨r,rP,rp,b,bw,neq,(name r n b).mpr
    ⟨rP,nw,bw,fun y yr => ((hc y).mp ((read y).mp yr).2).2⟩⟩

include Z in
theorem gh_larson_ordinal_relabel_digit_separation
    {w α β P S Q B τ ep er Q' B' τ' : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (po : M.IsSetSurjectiveOnto J ep α P)
    (src : GhLarsonDigitSeparation w P Q τ) :
    GhLarsonDigitSeparation w α Q' τ' := by
  intro i n m ia nw mw no
  obtain ⟨p,pp,ip⟩ := pf.2.1 i ia
  obtain ⟨r,rp,rbelow,b,bw,ne,h⟩ := src p n m pp nw mw (fun h => no ((rel.name i n m).mpr ⟨p,ip,h⟩))
  obtain ⟨j,ja,jr⟩ := po r rp
  exact ⟨j,ja,(rel.order j i).mpr ⟨r,p,jr,ip,rbelow⟩,b,bw,ne,(rel.name j n b).mpr ⟨r,jr,h⟩⟩

set_predicate GhLarsonDigitOther / ghLarsonDigitOther_m (w F L d p n m) in M :=
  ⟪∃ m' ∈ w, ¬ Formula.satisfies_extensionalEq_iff_eq(m',m) ∧ GhLarsonDigitAtom(w,F,L,d,p,n,m')⟫

def GhLarsonLocalDigitSeparation (w F L d A pc oc : M.Domain) : Prop :=
  ∀ p n m k, M.mem n w → M.mem m w → GhLarsonDigitLabel F n m k → GhSliceLocalRel L d pc p p →
    (¬ GhSliceLocalRel L d k p p) →
    ∃ r, M.mem r A ∧ GhSliceLocalRel L d oc r p ∧ GhLarsonDigitOther w F L d r n m

theorem gh_larson_atomic_digit_separation
    {w T F L d A P Q B τ pc bc oc hc : M.Domain}
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (view : GhLarsonAtomicView w A P Q B τ pc bc oc hc F (GhSliceLocalRel L d))
    (typed : ∀ k a b, GhSliceLocalRel L d k a b → M.mem a A ∧ M.mem b A)
    (src : GhLarsonDigitSeparation w P Q τ) :
    GhLarsonLocalDigitSeparation w F L d A pc oc := by
  let sym := GhLarsonAtomLabels.ordinal_symbols Z S
  intro p n m k nw mw lab pp no
  have pa := (typed pc p p pp).1
  have pP := (view.condition p pa).mpr pp
  obtain ⟨t,tp,tk⟩ := lab
  obtain ⟨r,rP,rp,b,bw,ne,rb⟩ := src p n m pP nw mw
    (fun h => no ((view.value p n m t k pa nw mw tp tk).mp h))
  have ra := view.condSubset r rP
  obtain ⟨u,j,uj,jw,jd⟩ := sym.digit n b nw bw
  exact ⟨r,ra,(view.order r p ra pa).mp rp,b,bw,ne,j,jw,⟨u,uj,jd⟩,
    (view.value r n b u j ra nw bw uj jd).mp rb⟩

/-- Reading a name entry as forcing really is valid once the
opposition law is established; dense extension is not silently
identified with a raw syntactic edge. -/
def GhLarsonForcesDigit (P Q τ p n m : M.Domain) : Prop :=
  ∀ r, M.mem r P → Rd_entry_d r p Q → ∃ s, M.mem s P ∧ Rd_entry_d s r Q ∧ GhLarsonNamePair τ s n m

theorem gh_larson_forces_digit_iff {w X P Q B τ p n m : M.Domain}
    (shape : GhLarsonForcingShape w X P Q B τ)
    (sep : GhLarsonDigitSeparation w P Q τ)
    (pp : M.mem p P) (nw : M.mem n w) (mw : M.mem m w) :
    GhLarsonForcesDigit P Q τ p n m ↔ GhLarsonNamePair τ p n m := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro no
    obtain ⟨r,rp,rp',b,_,ne,rb⟩ := sep p n m pp nw mw no
    obtain ⟨s,_,sr,sm⟩ := f r rp rp'
    exact ne (shape.nameSingle s n b m (shape.nameOpen r s n b rb sr) sm)
  · intro h r rp rp'
    exact ⟨r,rp,shape.reflexive r rp,shape.nameOpen p r n m h rp'⟩

theorem GhLarsonGenericStructure.exact_deciding_rows
    {w X P Q B τ : M.Domain}
    (code : GhLarsonGenericStructure Z w X P Q B τ)
    (sep : GhLarsonDigitSeparation w P Q τ) :
    ∀ n, M.mem n w → ∃ i C, Rd_entry_d i C B ∧
      ∀ p, M.mem p C ↔ M.mem p P ∧ ∃ m, M.mem m w ∧ GhLarsonForcesDigit P Q τ p n m := by
  intro n nw
  obtain ⟨i,C,ic,row⟩ := code.digitRows n nw
  refine ⟨i,C,ic,fun p => ⟨?_,?_⟩⟩
  · intro pc
    obtain ⟨m,mw,dig⟩ := (row p).mp pc
    have pP := (code.shape.nameBound p n m dig).1
    exact ⟨pP,m,mw,(gh_larson_forces_digit_iff code.shape sep pP nw mw).mpr dig⟩
  · rintro ⟨pP,m,mw,dig⟩
    exact (row p).mpr ⟨m,mw,(gh_larson_forces_digit_iff code.shape sep pP nw mw).mp dig⟩

#print axioms gh_larson_partition_digit_separation
#print axioms gh_larson_ordinal_relabel_digit_separation
#print axioms gh_larson_atomic_digit_separation
#print axioms gh_larson_forces_digit_iff
#print axioms GhLarsonGenericStructure.exact_deciding_rows
end UltimateL.Intro.RankMarker
