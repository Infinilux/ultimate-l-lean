import UBVopenkaName
import YesMetaZFC.Model.SetTheory.Internal.Quotient
import YesMetaZFC.SetTheory.Collapse.RelationIso
import YesMetaZFC.Model.Forcing.Ground.Collapse
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

private set_predicate hf_atom_d / hf_atom_m (B R z p x y) bound in M satisfies hf_atom_shape :=
  ⟪eq_force_sat_l(B,R,z,p,x,y)⟫
private set_predicate hf_mem_d / hf_mem_m (B R z p x y) bound in M satisfies hf_mem_shape :=
  ⟪mem_force_sat_l(B,R,z,p,x,y)⟫

private noncomputable def hf_rel_atom (k : Bool) : Formula 1 6 :=
  if k then hf_atom_m else hf_mem_m
private theorem hf_rel_closed (k : Bool) : (hf_rel_atom k).FreeClosed := by
  cases k <;> simp -implicitDefEqProofs [hf_rel_atom,hf_atom_m,hf_mem_m]

/-- An actual quotient of a bounded *closed* support of names in the
genuine HOD[S] ground. It is not the unrestricted host name quotient. -/
structure HodSupportQuot
    (B R z A : (N).Domain) (G0 F Q L : M.Domain) : Prop where
  function : Fn0_d A.val Q F
  onto : ∀ q,M.mem q Q → ∃ t,Rd_entry_d t q F
  kernel : ∀ s t x y a b,Qval_d N B R z (fun p => M.mem p.val G0) s x →
    Qval_d N B R z (fun p => M.mem p.val G0) t y → Rd_entry_d s.val a F → Rd_entry_d t.val b F →
    (a=b ↔ x=y)
  member : ∀ s t x y a b,Qval_d N B R z (fun p => M.mem p.val G0) s x →
    Qval_d N B R z (fun p => M.mem p.val G0) t y → Rd_entry_d s.val a F → Rd_entry_d t.val b F →
    (Rd_entry_d a b L ↔ (extension_l N W B R z (fun p => M.mem p.val G0)).mem x y)

theorem hod_support_quotient {B R z A : (N).Domain} {G0 : M.Domain}
    (order : Cond_order_d N B R z)
    (generic : Generic_d N B R z (fun p => M.mem p.val G0))
    (supp : Supp_d N B A) (Gsub : M.MemberSubset G0 B.val) :
    ∃ F Q L,HodSupportQuot Z S B R z A G0 F Q L := by
  -- Keep the existing public parameter for compatibility.
  have _ := Gsub
  let G : (N).Domain → Prop := fun p => M.mem p.val G0
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  let ρ : Env M 5 := ⟨fun i => [S,B.val,R.val,z.val,G0].get i,fun _ => S⟩
  let φ (k : Bool) : BinarySchema 5 := {
    code := closedₛ[⟨⟨rfl,rfl⟩,ha_closed_l false _ _ rfl rfl,ha_rel_closed_l false (hf_rel_atom k) (hf_rel_closed k) _ _ rfl (fun _ => rfl)⟩]
      Formula.existsMem (.bound 6)
        (.conj (ha_m false (.bound 3) .newest)
          (ha_rel_m false (hf_rel_atom k) (.bound 3)
            (fun i => .bound (([4,5,6,0,2,1] : List (Fin 8)).get i)))) }
  -- A version with the exact scope of the actual accepted set.
  have hit (k : Bool) (s t : (N).Domain) : (φ k).denote ρ s.val t.val ↔
      ∃ p,G p ∧ (if k then Eq_force_d N B R z p s t else Mem_force_d N B R z p s t) := by
    have decode (p : (N).Domain) := ha_rel_sat_l Z false S (hf_rel_atom k) (hf_rel_closed k)
      (⟨fun i => [B,R,z,p,s,t].get i,fun _ => t⟩ : Env N 6)
      (((ρ.push s.val).push t.val).push p.val) (.bound 3)
      (fun i => .bound (([4,5,6,0,2,1] : List (Fin 8)).get i)) rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))
    have atom (p : (N).Domain) : Formula.satisfies (⟨fun i => [B,R,z,p,s,t].get i,fun _ => t⟩ : Env N 6) (hf_rel_atom k) ↔
        (if k then Eq_force_d N B R z p s t else Mem_force_d N B R z p s t) := by
      cases k <;> simp only [hf_rel_atom,Bool.false_eq_true,ite_false,ite_true,hf_atom_m,hf_mem_m,
        eq_force_sat_l N W.1,mem_force_sat_l N W.1] <;> rfl
    apply (BinarySchema.read_open _ _ ρ s.val t.val).trans
    simp only [Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,ha_sat_l Z.1]
    exact ⟨fun ⟨p,pG,hp,h⟩ => ⟨⟨p,hp⟩,pG,(atom ⟨p,hp⟩).mp ((decode ⟨p,hp⟩).mp h)⟩,
      fun ⟨p,pG,h⟩ => ⟨p.val,pG,p.property,(decode p).mpr ((atom p).mpr h)⟩⟩
  obtain ⟨E,_,eqs⟩ := ZF.exists_setRelationOn_of_denote Z J (φ true) ρ A.val
  obtain ⟨V,_,mems⟩ := ZF.exists_setRelationOn_of_denote Z J (φ false) ρ A.val
  have eqRead (s t : (N).Domain) {x y} (sa : M.mem s.val A.val) (ta : M.mem t.val A.val)
      (sx : Qval_d N B R z G s x) (ty : Qval_d N B R z G t y) : Rd_entry_d s.val t.val E ↔ x=y :=
    (eqs s.val t.val).trans ((and_iff_right sa).trans
      ((and_iff_right ta).trans ((hit true s t).trans (qval_eq_l order W generic sx ty))))
  have memRead (s t : (N).Domain) {x y} (sa : M.mem s.val A.val) (ta : M.mem t.val A.val)
      (sx : Qval_d N B R z G s x) (ty : Qval_d N B R z G t y) :
      Rd_entry_d s.val t.val V ↔ (extension_l N W B R z G).mem x y :=
    (mems s.val t.val).trans ((and_iff_right sa).trans
      ((and_iff_right ta).trans ((hit false s t).trans (qval_mem_forcing_l order W generic sx ty))))
  have intr (s : M.Domain) (sa : M.mem s A.val) : Hb_d S s := ha_trans_l A.property sa
  have val (s : M.Domain) (sa : M.mem s A.val) : ∃ x,Qval_d N B R z G ⟨s,intr s sa⟩ x :=
    name_value_l ⟨A,sa,supp⟩
  have equiv : Qt_equiv_d A.val E := by
    refine ⟨?_,?_,?_⟩
    · intro s sa
      obtain ⟨x,sx⟩ := val s sa
      exact (eqRead _ _ sa sa sx sx).mpr rfl
    · intro s t st
      obtain ⟨sa,ta,_⟩ := (eqs s t).mp st
      obtain ⟨x,sx⟩ := val s sa
      obtain ⟨y,ty⟩ := val t ta
      exact (eqRead _ _ ta sa ty sx).mpr ((eqRead _ _ sa ta sx ty).mp st).symm
    · intro s t u st tu
      obtain ⟨sa,ta,_⟩ := (eqs s t).mp st
      obtain ⟨_,ua,_⟩ := (eqs t u).mp tu
      obtain ⟨x,sx⟩ := val s sa
      obtain ⟨y,ty⟩ := val t ta
      obtain ⟨z',uz⟩ := val u ua
      exact (eqRead _ _ sa ua sx uz).mpr (((eqRead _ _ sa ta sx ty).mp st).trans ((eqRead _ _ ta ua ty uz).mp tu))
  obtain ⟨F,Q,quotient⟩ := qt_map_exists_l Z A.val E
  have ker (s t : (N).Domain) {x y a b} (sx : Qval_d N B R z G s x) (ty : Qval_d N B R z G t y)
      (sa : Rd_entry_d s.val a F) (tb : Rd_entry_d t.val b F) : a=b ↔ x=y :=
    (quotient.kernel_l Z.1 equiv sa tb).trans (eqRead s t (quotient.function.bound_l sa).1 (quotient.function.bound_l tb).1 sx ty)
  obtainₛ L,_relation,law := ⟪a,b ∈ Q | ∃ s t,rd_entry0_sat_l(s,a,F) ∧ rd_entry0_sat_l(t,b,F) ∧ rd_entry0_sat_l(s,t,V)⟫ using J
  refine ⟨F,Q,L,quotient.function,fun q qq => (quotient.range q).mp qq,fun s t x y a b => ker s t,?_⟩
  intro s t x y a b sx ty sa tb
  constructor
  · intro ab
    obtain ⟨_,_,u,v,ua,vb,uv⟩ := (law a b).mp ab
    obtain ⟨x',ux⟩ := val u (quotient.function.bound_l ua).1
    obtain ⟨y',vy⟩ := val v (quotient.function.bound_l vb).1
    have ex : x'=x := (ker _ _ ux sx ua sa).mp rfl
    have ey : y'=y := (ker _ _ vy ty vb tb).mp rfl
    exact ex ▸ ey ▸ (memRead _ _ (quotient.function.bound_l ua).1 (quotient.function.bound_l vb).1 ux vy).mp uv
  · intro xy
    exact (law a b).mpr ⟨(quotient.function.bound_l sa).2,(quotient.function.bound_l tb).2,
      s.val,t.val,sa,tb,(memRead _ _ (quotient.function.bound_l sa).1 (quotient.function.bound_l tb).1 sx ty).mpr xy⟩

#print axioms hod_support_quotient
end UltimateL.HODSeat.RelativeDegree.Vopenka
