import UltimateL_WoodinGHSlidingCatalog
import UltimateL_WoodinGHNestedReady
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

set_predicate GhSlideOn / ghSlideOn_m (S U R β D L i F) in M :=
  ⟪F ∈ U ∧ ∃ d ∈ β, ∃ b ∈ β, ∃ C ∈ U, ∃ H ∈ U,
    rd_entry0_sat_l(i,d,L) ∧ d ∈ b ∧ Relative.ja_value_sat_l(S,b,C) ∧
    S ∈ H ∧ H ⊆ C ∧ Fn0_d(R,H,F) ∧ (∀ y ∈ H, ∃ r ∈ R, rd_entry0_sat_l(r,y,F)) ∧
    GhSlideClosed(D,C,H)⟫

set_predicate GhSlideKeep / ghSlideKeep_m (R F G) in M :=
  ⟪∀ r ∈ R, ∀ y, rd_entry0_sat_l(r,y,F) → ∃ s ∈ R, rd_entry0_sat_l(s,y,G)⟫

set_predicate GhSlideNext / ghSlideNext_m (R p q) in M :=
  ⟪∃ i j F G, kpair0_sat_l(p,i,F) ∧ kpair0_sat_l(q,j,G) ∧ KP.succ0_sat_l(j,i) ∧
    GhSlideKeep(R,F,G)⟫

include Z in
set_option maxHeartbeats 1550000 in
/-- Dependent choice is in the ambient model, on genuine pairs (i,F).
The induction puts the correct internal stage index in each pair. -/
theorem gh_sliding_dc (hw : M.IsOmega w) (dc : Dc_d J w)
    (e0 : ∀ x, ¬ M.mem x e) (ew : M.mem e w) (init : GhSlideOn S U R β D L e F)
    (advance : ∀ i j A, M.mem i w → M.mem j w → M.SuccessorOf j i →
      GhSlideOn S U R β D L i A →
      ∃ B, GhSlideOn S U R β D L j B ∧ GhSlideKeep R A B) :
    ∃ Q, M.IsSetFunctionFromTo J Q w U ∧ Rd_entry_d e F Q ∧
      (∀ i A, Rd_entry_d i A Q → GhSlideOn S U R β D L i A) ∧
      ∀ i j A B, M.SuccessorOf j i → Rd_entry_d i A Q → Rd_entry_d j B Q → GhSlideKeep R A B := by
  obtainₛ P,box := ⟪w × U⟫ using J
  obtainₛ V,cut := ⟪p ∈ P | ∃ i ∈ w, ∃ A ∈ U, kpair0_sat_l(p,i,A) ∧ GhSlideOn(S,U,R,β,D,L,i,A)⟫
  obtainₛ G,_rel,edge := ⟪p,q ∈ V | GhSlideNext(R,p,q)⟫ using J
  have mem {p i A} (iw : M.mem i w) (pa : KPair_d M p i A)
      (sa : GhSlideOn S U R β D L i A) : M.mem p V :=
    (cut p).mpr ⟨(box p).mpr ⟨i,iw,A,sa.1,pa⟩,i,iw,A,sa.1,pa,sa⟩
  have serial p (pv : M.mem p V) : ∃ q, M.mem q V ∧ Rd_entry_d p q G := by
    obtain ⟨_,i,iw,A,_,pa,sa⟩ := (cut p).mp pv
    obtain ⟨j,sj,jw⟩ := hw.1.2 i iw
    obtain ⟨B,sb,keep⟩ := advance i j A iw jw sj sa
    obtain ⟨q,qb⟩ := J.total j B
    have qv := mem jw qb sb
    exact ⟨q,qv,(edge p q).mpr ⟨pv,qv,i,j,A,B,pa,qb,sj,keep⟩⟩
  obtain ⟨p,pf⟩ := J.total e F
  obtain ⟨N,nf,start,adj⟩ := dc V G p (mem ew pf init) serial
  have aligned : ∀ i, M.mem i w → ∀ a, Rd_entry_d i a N → ∃ A, KPair_d M a i A := by
    apply hw.induction (fun i => ∀ a, Rd_entry_d i a N → ∃ A, KPair_d M a i A)
    · obtainₛ T,tt := ⟪i ∈ w | ∀ a, rd_entry0_sat_l(i,a,N) → ∃ A, kpair0_sat_l(a,i,A)⟫
      exact ⟨T,tt⟩
    · intro i ie a ia
      obtain rfl := Z.1.eq_of_same_members i e (fun t => iff_of_false (ie t) (e0 t))
      obtain rfl := nf.1.2 i _ _ ia (start _ ie)
      exact ⟨F,pf⟩
    · intro i iw ih j sj a ja
      obtain ⟨b,_,ib⟩ := nf.2.2 i iw
      obtain ⟨A,ba⟩ := ih b ib
      obtain ⟨_,_,k,l,_,B,bk,al,sl,_⟩ := (edge b a).mp (adj i j b a sj ib ja)
      obtain ⟨rfl,_⟩ := kpair_injective_l M ba bk
      obtain rfl := sj.eq Z.1 sl
      exact ⟨B,al⟩
  obtainₛ (point) Q,qf,qr := ⟪i ∈ w ↦ A ∈ U |
    ∃ a ∈ V, rd_entry0_sat_l(i,a,N) ∧ kpair0_sat_l(a,i,A)⟫ using J
  case value =>
    intro i iw
    obtain ⟨a,av,ia⟩ := nf.2.2 i iw
    obtain ⟨A,aa⟩ := aligned i iw a ia
    obtain ⟨_,j,_,B,bu,ab,_⟩ := (cut a).mp av
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M aa ab
    refine ⟨A,bu,⟨a,av,ia,aa⟩,?_⟩
    rintro C ⟨c,_,ic,cc⟩
    obtain rfl := nf.1.2 i _ _ ia ic
    exact (kpair_injective_l M aa cc).2
  refine ⟨Q,qf,(qr e F).mpr ⟨ew,p,mem ew pf init,start e e0,pf⟩,?_,?_⟩
  · intro i A ia
    obtain ⟨_,a,av,_,aa⟩ := (qr _ _).mp ia
    obtain ⟨_,j,_,B,_,ab,onB⟩ := (cut a).mp av
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M aa ab
    exact onB
  · intro i j A B sj ia jb
    obtain ⟨_,a,_,ina,aa⟩ := (qr _ _).mp ia
    obtain ⟨_,b,_,jnb,bb⟩ := (qr _ _).mp jb
    obtain ⟨_,_,k,l,C,E,ac,be,_,keep⟩ := (edge a b).mp (adj i j a b sj ina jnb)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M aa ac
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M bb be
    exact keep

#print axioms gh_sliding_dc
end UltimateL.Intro.RankMarker
