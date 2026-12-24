import UltimateL_WoodinSteelNamedSharpNormalize
/-! A single header mask, independent of the input real, works throughout a
continuous membership reduction, even when a named set is itself a real. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option linter.unnecessarySimpa false in
set_option maxHeartbeats 1600000 in
theorem named_padded_rows {w V R C B o l t b}
    (real : Baire_d I w R) (rank : V_d I w V) (base : NamedBase (M:=M) C R B)
    (zero : Num_d 0 o) (one : Num_d 1 l) (two : Num_d 2 t) (br : M.mem b R)
    (r : List {y // M.mem y B}) :
    ∃ (xs : List {y // M.mem y R}) (mask n : M.Domain), M.mem mask V ∧ M.mem n w ∧ ∀ (x) (xr : M.mem x R)
      (raw : M.Domain) (_rows : Wt_seq_d I (fun i => ((⟨x,(base x).mpr (.inl xr)⟩ :: r).get i).val) raw),
      ∃ q, Wt_seq_d I (fun i => ((⟨x,xr⟩ :: xs).get i).val) q ∧ M.IsSetFunctionFromTo I q n R ∧
        NamedPatch (M:=M) o l t C R mask q raw := by
  classical
  let U := {y // M.mem y B}
  let V' := {y // M.mem y R}
  let pad (y : U) : V' := if h : M.mem y.val R then ⟨y.val,h⟩ else ⟨b,br⟩
  let tag (y : U) := if M.mem y.val R then o else if y.val=C then l else t
  have ol : o≠l := fun h => by have := num_injective_l K zero (h.symm ▸ one); omega
  have ot : o≠t := fun h => by have := num_injective_l K zero (h.symm ▸ two); omega
  have lt' : l≠t := fun h => by have := num_injective_l K one (h.symm ▸ two); omega
  have flag (y : U) z : NamedFlag (M:=M) o l t C R (tag y) (pad y).val z ↔ z=y.val := by
    by_cases yr : M.mem y.val R
    · simp [NamedFlag,tag,pad,yr,ol,ot]
    · by_cases yc : y.val=C
      · simp only [NamedFlag,tag,ite_eq_right yr,ite_eq_left yc]; simp [Ne.symm ol,lt',yc]
      · have eq := ((base y.val).mp y.property).resolve_left yr
        have yy := eq.resolve_left yc
        simp only [NamedFlag,tag,ite_eq_right yr,ite_eq_right yc]; simp [Ne.symm ot,Ne.symm lt',yy]
  let flags : Fin (r.length+1) → M.Domain := Fin.cases o (fun i => tag (r.get i))
  obtain ⟨mask,ms⟩ := wt_seq_exists_l I K flags
  obtain ⟨n,nn⟩ := num_exists_l K (r.length+1)
  have nw := num_mem_l Z.1 real.1 nn
  have lim : M.IsLimitOrdinal w := ⟨real.1.isOrdinal K,real.1.1.1.imp (fun _ h => h.2),fun a aw => by
    obtain ⟨a',su,sw⟩ := real.1.1.2 a aw
    exact ⟨a',sw,su.predecessor_mem⟩⟩
  have fr (i : Fin (r.length+1)) : M.mem (flags i) V := by
    have fw : M.mem (flags i) w := by
      refine Fin.cases (motive := fun i => M.mem (flags i) w) (num_mem_l Z.1 real.1 zero) (fun i => ?_) i
      simp only [flags,Fin.cases_succ]
      unfold tag
      split
      · exact num_mem_l Z.1 real.1 zero
      · split
        · exact num_mem_l Z.1 real.1 one
        · exact num_mem_l Z.1 real.1 two
    exact ZF.v_ordinal_mem_l I Z rank fw
  have fm := ms.function_l I K nn fr
  obtain ⟨_,_,_,mv⟩ := ZF.v_finite_function_of_mem_l Z real.1 lim rank (ZF.v_ordinal_mem_l I Z rank nw) nw fm
  let xs := r.map pad
  refine ⟨xs,mask,n,mv,nw,?_⟩
  intro x xr raw rows
  let y : U := ⟨x,(base x).mpr (.inl xr)⟩
  let d (i : Fin (r.length+1)) : M.Domain := (pad ((y::r).get i)).val
  obtain ⟨q,qs⟩ := wt_seq_exists_l I K d

  have xy : pad y=(⟨x,xr⟩ : V') := by simp [pad,y,xr]
  have ro : (⟨x,xr⟩ :: xs : List V')=(y::r).map pad := by simp [xs,xy]
  let P (a : List V') := Wt_seq_d I (n:=a.length) (fun i => (a.get i).val) q
  have qm : P ((y::r).map pad) := by
    refine ⟨qs.pairs,?_⟩
    intro i v
    refine (qs.entries i v).trans ⟨?_,?_⟩
    · rintro ⟨j,jn,vj⟩
      exact ⟨⟨j.val,by simpa only [List.length_map,List.length_cons] using j.isLt⟩,jn,by simpa only [d,List.get_eq_getElem,List.getElem_map] using vj⟩
    · rintro ⟨j,jn,vj⟩
      exact ⟨⟨j.val,by simpa only [List.length_map,List.length_cons] using j.isLt⟩,jn,by simpa only [d,List.get_eq_getElem,List.getElem_map] using vj⟩
  have qs' := (congrArg P ro).mpr qm
  refine ⟨q,qs',qs.function_l I K nn (fun i => (pad ((y::r).get i)).property),?_⟩
  apply named_patch_seq Z rows qs ms
  intro j v
  have same : flags j=tag ((y::r).get j) := by
    refine Fin.cases (motive := fun j => flags j=tag ((y::r).get j)) ?_ (fun i => ?_) j
    · simp [flags,tag,y,xr]
    · rfl
  rw [same]
  exact flag _ v

end UltimateL.Intro.RankMarker.SteelCaseTwo
