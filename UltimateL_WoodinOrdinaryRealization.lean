import UltimateL_WoodinOrdinaryRStar

/-!
# Exact cuts and a single ground name valid for every target generic

No generic was used in the graph construction. Thus the relabelled name
chosen *before* any generic can be used on an arbitrarily prescribed
ordinary collapse extension. The pullback pushes back to exactly the same
filter. At product length n the named cut is sup { A(i)+1 | i<n }.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {w δ A K P R Q S F : M.Domain}

def ExactCuts (W : M.Models ZF) (w A δ F : M.Domain) : Prop :=
  ∀ n, M.mem n w → ∀ D V, Fp_prefix_d W w A n D V →
    ∃ s : Slice W w δ F D V, Cut (M:=M) A n s.α

private theorem back_to_same (hw : M.IsOmega w) (hi : Levy Z w δ K Q S)
    (dense : Dmap_d P R P Q S Q F) {H} (hg : Generic_d M Q S Q H) :
    Push_generic_d Q S F (Pull_generic_d M F H) = H := by
  obtain ⟨a,aq,top⟩ := Levy.top Z hw hi
  have o := Levy.poset Z hi
  have localMap : Dmap_at_d P R P Q S Q F a :=
    ⟨dense.regular_l o,dense.functional,fun p q pq =>
      ⟨(dense.domain p q pq).2.1,(dense.domain p q pq).2.2,top q (dense.domain p q pq).2.1⟩,
      fun q hq => dense.dense q hq.1 hq.2.1⟩
  obtain ⟨q,qh⟩ := hg.inhabited
  exact localMap.push_pull_l Z o hg (hg.upward q a qh aq (top q (hg.proper q qh).1))

/-- Every prescribed ordinary generic has a product presentation. In
particular both the dense diagram and the ℝ* name are chosen uniformly,
with all quantifiers on the original ground side of the comparison. -/
theorem ordinary_realization (a : Ladder Z w δ A)
    (prod : Fp_product_d Z w A P R) (hi : Levy Z w δ K Q S) :
    ∃ F r t, Dmap_d P R P Q S Q F ∧ ExactCuts Z w A δ F ∧
      Rp_name_d Z w A P r ∧ Nmap_d M F r t ∧ Name_d M Q t ∧
      ∀ H, Generic_d M Q S Q H →
        let G := Pull_generic_d M F H
        let E := extension_l M Z Q S Q H
        Generic_d M P R P G ∧ Push_generic_d Q S F G = H ∧
        ∃ f X, Relabel Z P R Q S F G H f ∧
          (∀ x, Rp_value_d Z w A P R G x ↔ StandardRStar Z w δ Q S H (f x)) ∧
          Qval_d M P R P G r X ∧ Qval_d M Q S Q H t (f X) ∧
          ∀ y, E.mem y (f X) ↔ StandardRStar Z w δ Q S H y := by
  obtain ⟨_,_,F,d,graph,dense,_,sliced⟩ := ordinary_dense_system C a prod hi
  obtain ⟨r,name⟩ := rp_name_exists_l Z a.omega a.seq prod
  obtain ⟨t,rt⟩ := nmap_exists_l M Z F r
  have nt := nmap_name_l M Z (fun p y py => (dense.domain p y py).2.1) rt
  refine ⟨F,r,t,dense,?_,name,rt,nt,?_⟩
  · intro n nw D V pre
    obtain ⟨s,eq⟩ := slice_at_cut C a.omega a.height a.seq prod hi dense nw pre
      (d.cuts n nw).1 (readsCut_of_blocks C a.omega (fold_blocks C d graph) n nw)
    exact ⟨s,eq.symm ▸ (d.cuts n nw).2⟩
  · intro H hg G E
    obtain ⟨gg,f,full⟩ := relabel_of_pull Z (prod.order_l Z) (Levy.poset Z hi) dense hg
      (show Pull_generic_d M F H = G from rfl)
    have read := rp_iff_standard C a.omega a.height a.seq prod hi dense sliced gg hg rfl full
    obtain ⟨X,rx,ext⟩ := name.value_l Z a.omega a.seq prod gg
    refine ⟨gg,back_to_same C a.omega hi dense hg,f,X,full,read,rx,full.values X r t rx rt,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := full.onto y
    exact (full.mem x X).symm.trans ((ext x).trans (read x))

/-- The bounded-union predicate actually cuts out a set in every
ordinary quotient. Only the sequence and the standard poset are inputs. -/
theorem standard_rstar_name (a : Ladder Z w δ A) (hi : Levy Z w δ K Q S) :
    ∃ t, Name_d M Q t ∧ ∀ H, Generic_d M Q S Q H →
      let E := extension_l M Z Q S Q H
      ∃ X, Qval_d M Q S Q H t X ∧ ∀ y, E.mem y X ↔ StandardRStar Z w δ Q S H y := by
  obtain ⟨_,_,prod⟩ := fp_product_l Z a.omega a.seq
  obtain ⟨_,_,t,_,_,_,_,nt,run⟩ := ordinary_realization C a prod hi
  refine ⟨t,nt,?_⟩
  intro H hg E
  obtain ⟨_,_,f,X,_,_,_,tx,ext⟩ := run H hg
  exact ⟨f X,tx,ext⟩

#print axioms ordinary_realization
#print axioms standard_rstar_name
end UltimateL.Intro.WeakCollapse.ProductLevy
