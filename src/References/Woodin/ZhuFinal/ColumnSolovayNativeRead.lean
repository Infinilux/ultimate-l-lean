import ColumnSolovayNames
import ColumnSolovayBodyRead
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R f g E P T F x p z : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (sub : M.MemberSubset E R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F →
      (Rd_entry_d a b P ↔ M.mem u v))

def litName (i : Fin 5) : Fin 8 := ⟨i.val+3,by omega⟩

def ActualExtra (T x f g p z : M.Domain) (ψ : Rt_form_m 3) (sign : Bool) : Prop :=
  ∃ (ne : Nonempty {u // M.mem u T}) (η : Env (rt_model_l T ne) 8),
    Formula.satisfies η (extra ψ sign) ∧
    ∀ i : Fin 5, (η.bound (litName i)).val = [x,f,g,p,z].get i

set_option maxHeartbeats 1500000 in
include real dc idx sub read wf edge in
theorem actual_extra_read (hne : ∃ a, M.mem a R) (all : M.MemberSubset R T)
    (ψ : Rt_form_m 3) (sign : Bool) (xr : M.mem x R) (pr : M.mem p R) (zr : M.mem z R) :
    Rt_truth_d E R (chartNames ψ sign) (fun i=>[z,x,f,g,p].get i) ↔
      ActualExtra T x f g p z ψ sign := by
  let l : Fin 5 → M.Domain := fun i => [x,f,g,p,z].get i
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have lr : ∀ i, M.mem (l i) R := Fin.cases xr (Fin.cases fr (Fin.cases gr (Fin.cases pr (Fin.cases zr (fun i=>i.elim0)))))
  let cg := gh_forward_congr Z wf edge
  let ne : Nonempty {u // M.mem u T} := ⟨⟨x,all x xr⟩⟩
  let N := rt_model_l T ne
  rw [names_read]
  constructor
  · rintro ⟨n,hr,body⟩
    have named (i : Fin 8) := wf.function.2.1 (n i) (hr i)
    let η : Env N 8 := ⟨fun i=>⟨(named i).choose,(named i).choose_spec.1⟩,fun _=>⟨x,all x xr⟩⟩
    have rows (i : Fin 8) : Rd_entry_d (n i) (η.bound i).val F := (named i).choose_spec.2
    obtain ⟨good,r3,r4,r5,r6,r7⟩ := (body_read Z real dc idx sub read wf edge hne ne ψ sign n hr xr pr zr η rows).mp body
    have rr : ∀ i : Fin 5, GhRealRow Z w R P (n (litName i)) (l i) :=
      Fin.cases r3 (Fin.cases r4 (Fin.cases r5 (Fin.cases r6 (Fin.cases r7 (fun i=>i.elim0)))))
    exact ⟨ne,η,good,fun i => (fn0_function_l K wf.function).1.2 _ _ _ (rows (litName i)) (gh_real_row_value Z wf cg (rr i))⟩
  · rintro ⟨ny,η,good,lit⟩
    have choice := gh_choice_of_dc Z real.1 hne dc
    have pick (i : Fin 8) : ∃ a, M.mem a R ∧ Rd_entry_d a (η.bound i).val F ∧
        ∀ j : Fin 5, i=litName j → GhRealRow Z w R P a (l j) := by
      by_cases hi : i.val<3
      · obtain ⟨a,ar,ax⟩ := wf.onto (η.bound i).val (η.bound i).property
        exact ⟨a,ar,ax,fun j eq => (show False from by
          have v := congrArg Fin.val eq
          change i.val=j.val+3 at v
          omega).elim⟩
      · let j : Fin 5 := ⟨i.val-3,by omega⟩
        have ji : i=litName j := Fin.ext (by change i.val=i.val-3+3; omega)
        obtain ⟨a,ar,row,ax⟩ := gh_real_row_of_cover Z real choice all wf edge (lr j)
        refine ⟨a,ar,?_ ,?_⟩
        · rw [ji,lit j]
          exact ax
        · intro k eq
          have jk : j=k := Fin.ext (by
            have v := congrArg Fin.val (ji.symm.trans eq)
            change j.val+3=k.val+3 at v
            omega)
          exact jk ▸ row
    let n : Fin 8→M.Domain := fun i=>(pick i).choose
    have hr i : M.mem (n i) R := (pick i).choose_spec.1
    have rows i : Rd_entry_d (n i) (η.bound i).val F := (pick i).choose_spec.2.1
    have rr (j : Fin 5) : GhRealRow Z w R P (n (litName j)) (l j) :=
      (pick (litName j)).choose_spec.2.2 j rfl
    refine ⟨n,hr,(body_read Z real dc idx sub read wf edge hne ny ψ sign n hr xr pr zr η rows).mpr ?_⟩
    exact ⟨good,rr 0,rr 1,rr 2,rr 3,rr 4⟩

#print axioms actual_extra_read
end EmptyBasis
end UltimateL.Intro.RankMarker
