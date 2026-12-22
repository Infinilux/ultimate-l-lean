import UltimateL_PrelimRejection
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}
    (Z : M.Models ZF) (Y : N.Models ZF) (H : D.Models ZF)
    (j : M.Domain → N.Domain) (el : Pe_d (M:=M) (N:=N) j)
    (e : N.Domain → D.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, D.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {B R z p s t V : M.Domain}

include ei ef

theorem wellFounded_preimage (wf : WellFounded D.mem) : WellFounded N.mem := by
  refine Subrelation.wf (r:=InvImage D.mem e) (fun {x y} h => ?_) (InvImage.wf e wf)
  exact (image_member_l e ei ef).mpr h

include Z Y H el

/-- Extract the offending name inside the collapsed ground, with
all the hypotheses required by the low-name contradiction. Only
the *parameter* name needs a specified preimage under j. -/
theorem negative_witness (wf : WellFounded D.mem)
    (O : Cond_order_d M B R z) (O' : Cond_order_d D (e (j B)) (e (j R)) (e (j z)))
    {G} (gen : Generic_d M B R z G) (gp : G p)
    (φ : Delta0BinarySchema 1) {a : (extension_l M Z B R z G).Domain}
    (sa : Qval_d M B R z G s a)
    {w : D.Domain} (wv : D.mem w (e (j V))) (hw : Name_d D (e (j B)) w)
    (f : Rejects D (e (j B)) (e (j R)) (e (j z)) (e (j p)) φ (e (j s)) w) :
    ∃ t, D.mem (e (j t)) (e (j V)) ∧
      ∃ x : (extension_l M Z B R z G).Domain, Qval_d M B R z G t x ∧
        ∀ y, ¬ Formula.satisfies ((argumentPair (extension_l M Z B R z G) a x).push y)
          φ.code.erase := by
  have n := full_name Y H e ei ef ((elementary_name Z Y j el).mp (qval_name_l sa))
  obtain ⟨_,t,tv,nt,force⟩ := collapse_rejection Z Y H j el e ei ef
    (wellFounded_preimage e ei ef wf) O O' (gen.proper p gp).1 (gen.proper p gp).2 φ n wv hw f
  obtain ⟨x,tx⟩ := name_value_l (R:=R) (z:=z) (U:=G) nt
  exact ⟨t,(image_member_l e ei ef).mpr ((elementary_mem el).mpr tv),
    x,tx,rejected_generic Z O gen φ sa tx gp force⟩

end UltimateL.Prelim
