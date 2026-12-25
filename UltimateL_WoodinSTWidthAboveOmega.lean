import UltimateL_WoodinSTWidthSupremum
import UltimateL_WoodinGHDiagonalUpper
import UltimateL_WoodinGHSectionClosed

/-! An explicit countable node table excludes a common alphabet ≤ ω.
Rows are just digit cylinders; only countable choice is used to
synchronize their trees. The diagonal argument does not postulate
a universal Suslin set or a prewellordering bound. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Category
variable {w R θ δ F Q z : M.Domain}

/-- The node set is internally countable. Encode each of its subsets
by the characteristic real and read membership with a digit tree. -/
theorem gh_st_digit_table (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (pair : M.IsCartesianProduct J Q w w)
    (space : Fseq_space_d J w Q F)
    (bound : ∀ Y, GhPresented Z w R θ Y → GhOrdinaryProjection Z w w Y) :
    ∃ L, GhNodeTable Z w R F Q F L := by
  have ww : M.CardinalLessOrEqual J w w := ZF.exists_inclusionInjection Z J (fun _ => id)
  have inf : M.IsInfiniteCardinal J w w := ⟨ZF.omega_cardinal_l J Z real.1,ww⟩
  obtain ⟨f,inj⟩ := ZF.fseq_bound_l J Z real.1 inf
    (ZF.infinite_product_l J Z real.1 inf ww ww pair) space
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtain ⟨e,step,ew⟩ := real.1.1.2 z zw
  have ne : z ≠ e := fun eq => empty z (eq.symm ▸ step.predecessor_mem)
  obtainₛ P,pow := ⟪𝒫(F)⟫
  obtainₛ V,un := ⟪w ∪ P⟫
  obtainₛ W,_rel,read := ⟪i,T ∈ V | ∀ x ∈ R,
    tp_projection_sat_l(w,w,Q,F,T,x) ↔ rd_entry0_sat_l(i,z,x)⟫ using J
  have total i (iw : M.mem i w) : ∃ T, M.mem T P ∧ Rd_entry_d i T W := by
    obtainₛ A,ar := ⟪x ∈ R | rd_entry0_sat_l(i,z,x)⟫
    have cl : GhUnaryClosed (M:=M) w (fun x => Rd_entry_d i z x) := by
      intro x _ approx
      obtain ⟨n,s,nw⟩ := real.1.1.2 i iw
      obtain ⟨v,_,near,hit⟩ := approx n nw
      exact (near i s.predecessor_mem z).mpr hit
    obtain ⟨Y,pres,law⟩ := gh_pc_closed Z real ad dc th (gh_pc_universe Z real ad dc th) (A:=A)
      (fun x xf => (ar x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))) cl
    obtain ⟨Q',F',T,pair',space',tree,proj⟩ := bound Y pres
    obtain rfl : Q=Q' := Z.1.eq_of_same_members Q Q' fun x => (pair x).trans (pair' x).symm
    obtain rfl : F=F' := Z.1.eq_of_same_members F F' fun x => (space x).trans (space' x).symm
    have tp := (pow T).mpr tree.1
    refine ⟨T,tp,(read i T).mpr ⟨(un i).mpr (.inl iw),(un T).mpr (.inr tp),?_⟩⟩
    intro x xr
    have xf := fn0_of_function_l K ((real.2 x).mp xr)
    exact (proj x xf).trans (law x xf)
  obtain ⟨G,fn,sel⟩ := dc_uniformize_l Z real.1 dc total
  obtainₛ (point) L,lf,lt := ⟪d ∈ F ↦ T ∈ P | ∃ i, rd_entry0_sat_l(d,i,f) ∧ rd_entry0_sat_l(i,T,G)⟫ using J
  case value =>
    intro d df
    obtain ⟨i,iw,di⟩ := inj.1.2.2 d df
    obtain ⟨T,tp,it⟩ := fn.2.1 i iw
    refine ⟨T,tp,⟨i,di,it⟩,?_⟩
    rintro U ⟨j,dj,ju⟩
    obtain rfl := inj.1.1.2 d i j di dj
    exact (fn0_function_l K fn).1.2 i T U it ju
  refine ⟨L,lf.1,?_⟩
  intro Y yf
  obtainₛ D,im := ⟪i ∈ w | ∃ d ∈ Y, rd_entry0_sat_l(d,i,f)⟫
  obtain ⟨x,c⟩ := char_exists Z zw ew D
  have xr := (real.2 x).mpr (fn0_function_l K c.1)
  have law d T (dt : Rd_entry_d d T L) : Tp_projection_d J w w Q F T x ↔ M.mem d Y := by
    obtain ⟨_,i,di,it⟩ := (lt d T).mp dt
    have iw := inj.1.output_mem_of_pairMember di
    refine (((read i T).mp (sel i T it)).2.2 x xr).trans ((c.digit ne iw).trans ?_)
    refine (im i).trans ⟨?_,fun dy => ⟨iw,d,dy,di⟩⟩
    rintro ⟨_,d',dy,d'i⟩
    exact inj.2 d' d i d'i di ▸ dy
  refine ⟨x,xr,?_⟩
  intro d
  constructor
  · rintro ⟨T,dt,hit⟩
    exact (law d T dt).mp hit
  intro dy
  obtain ⟨T,_,dt⟩ := lf.2.2 d (yf d dy)
  exact ⟨T,dt,(law d T dt).mpr dy⟩

theorem gh_st_width_above_omega (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (sup : GhSTWidthSup Z w R θ δ) : M.mem w δ := by
  have no (dw : M.MemberSubset δ w) : False := by
    have omega Y (ys : GhSTSuslin Z w R Y) : GhOrdinaryProjection Z w w Y :=
      gh_projection_alphabet_injection Z real.1 (ZF.exists_inclusionInjection Z J dw) (sup.upper Y ys)
    have bound Y (p : GhPresented Z w R θ Y) : GhOrdinaryProjection Z w w Y := by
      obtain ⟨yr,_,q,_,_,oq,t,_⟩ := gh_two_suslin_of_presented Z real ad dc th p
      exact omega Y ⟨yr,q,oq,t⟩
    obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
    obtain ⟨U,un⟩ := gh_parameter_universe Z real idx
    obtain ⟨_,height,_,sub,_⟩ := gh_union_height Z real idx ad dc th un
    have wu := gh_union_omega Z real idx ad dc th un
    have wo := real.1.isOrdinal K
    have wt := sub w ((height w).mpr ⟨wu,wo⟩)
    obtainₛ Q,pair := ⟪w × w⟫ using J
    obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z real.1 Q
    obtain ⟨L,table⟩ := gh_st_digit_table Z real ad dc th pair fs bound
    have codes : GhDiagonalCodes Z w R θ Q F L := by
      intro Y _ p
      obtain ⟨Q',F',T,pair',fs',tree,proj⟩ := bound Y p
      obtain rfl : Q=Q' := Z.1.eq_of_same_members Q Q' fun x => (pair x).trans (pair' x).symm
      obtain rfl : F=F' := Z.1.eq_of_same_members F F' fun x => (fs x).trans (fs' x).symm
      obtain ⟨x,xr,read⟩ := gh_node_table_reads Z table tree.1
      exact ⟨x,xr,read.trans (proj x (fn0_of_function_l K ((real.2 x).mp xr)))⟩
    obtain ⟨E,p,er,pt,t,miss,_⟩ := gh_diagonal_omission Z real ad dc th wt pair fs table.1 codes
    have eu := gh_union_one_tree Z real idx ad dc th un wo wu er (omega E ⟨er,p,th.1.mem pt,t⟩)
    exact miss ((gh_union_presented_iff Z real idx ad dc th un er).mp eu)
  rcases KP.ordinal_trichotomy_l K sup.card.1 (real.1.isOrdinal K) with eq|lt|gt
  · exact (no (eq ▸ fun _ => id)).elim
  · exact (no ((real.1.isOrdinal K).transitive.memberSubset lt)).elim
  exact gt

#print axioms gh_st_digit_table
#print axioms gh_st_width_above_omega
end UltimateL.Intro.RankMarker
