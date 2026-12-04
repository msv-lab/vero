import JsonV2.Harness

/-!
# Json.Spec.Utils.Str

Frozen specifications for string utilities from `JSON.Utils.Str`.
-/

/-- The converted natural number is bounded by `base ^ str.length` when all digits are below the base. -/
def spec_parametricConversion_ToNat_bound (impl : RepoImpl) : Prop :=
  ∀ (str : List Char) (base : Nat) (digits : List (Char × Nat)),
  base > 0 →
  (∀ c ∈ str, ∃ p ∈ digits, p.1 = c) →
  (∀ c ∈ str, ∀ p ∈ digits, p.1 = c → p.2 < base) →
  impl.json.parametricConversion_ToNat_any str base digits < base ^ str.length

/-- Each character contributes its first matching digit value, or zero if the table has no match. -/
def spec_parametricConversion_ToNat_exact (impl : RepoImpl) : Prop :=
  ∀ (str : List Char) (base : Nat) (digits : List (Char × Nat)),
    impl.json.parametricConversion_ToNat_any str base digits =
      str.foldl (fun acc c =>
        acc * base + ((digits.find? fun digit => digit.1 == c).map Prod.snd).getD 0) 0

/-- Escape inserts the escape character immediately before each selected character. -/
def spec_parametricEscaping_Escape_exact (impl : RepoImpl) : Prop :=
  ∀ (str special : List Char) (esc : Char),
    impl.json.parametricEscaping_Escape str special esc =
      str.flatMap (fun c => if c ∈ special then [esc, c] else [c])

/-- Unescape consumes the character following an escape literally and rejects a dangling escape. -/
def spec_parametricEscaping_Unescape_exact (impl : RepoImpl) : Prop :=
  ∀ esc : Char,
    impl.json.parametricEscaping_Unescape [] esc = .ok [] ∧
    impl.json.parametricEscaping_Unescape [esc] esc = .error .escapeAtEOS ∧
    (∀ (c : Char) (rest : List Char),
      impl.json.parametricEscaping_Unescape (esc :: c :: rest) esc =
        (impl.json.parametricEscaping_Unescape rest esc).map (List.cons c)) ∧
    (∀ (c : Char) (rest : List Char), c ≠ esc →
      impl.json.parametricEscaping_Unescape (c :: rest) esc =
        (impl.json.parametricEscaping_Unescape rest esc).map (List.cons c))

/-- Escaping and then unescaping with the same escape character recovers the original string. -/
def spec_parametricEscaping_Unescape_Escape (impl : RepoImpl) : Prop :=
  ∀ (str : List Char) (special : List Char) (esc : Char),
  esc ∈ special →
  impl.json.parametricEscaping_Unescape (impl.json.parametricEscaping_Escape str special esc) esc = .ok str

/-- Concatenation agrees with joining by the empty separator. -/
def spec_concat_Join (impl : RepoImpl) : Prop :=
  ∀ (strs : List String), impl.json.concat strs = impl.json.join "" strs
